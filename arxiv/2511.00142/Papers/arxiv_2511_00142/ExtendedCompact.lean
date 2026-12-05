module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Hashemi Sababe, "On Kernels and
   Covariance Structures in Hilbert Space Gaussian Processes", arXiv:2511.00142,
   https://arxiv.org/abs/2511.00142. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2511_00142.Preliminaries

import PaperLib.Analysis.Bochner.PolyaCriterion
import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Transformed Operator Families, Compact RKHS Covariance Operators, and Examples

This module formalizes transformed dilation families, compactness criteria for reproducing kernel
Hilbert space covariance operators, finite-dimensional exponential and rational decay matrix
examples, and infinite-dimensional operator-valued kernel witnesses from Section 3 (second part) of
Saeed Hashemi Sababe, *"On Kernels and Covariance Structures in Hilbert Space Gaussian Processes"*
(`arXiv:2511.00142v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_00142.transformedDilationOp`,
  `Papers.arxiv_2511_00142.transformedRkhsCovOp`,
  `Papers.arxiv_2511_00142.transformedCovChain`,
  `Papers.arxiv_2511_00142.norm_transformedDilationOp_sq`,
  `Papers.arxiv_2511_00142.adjoint_transformedDilationOp_inducedSection`,
  `Papers.arxiv_2511_00142.transformedRkhsCovOp_inducedSection`,
  `Papers.arxiv_2511_00142.foldr_transformedRkhsCovOp_inducedSection`,
  `Papers.arxiv_2511_00142.fin_foldr_transformedRkhsCovOp_inducedSection`,
  `Papers.arxiv_2511_00142.transformedDilationOp_comp_adjoint_inducedSection`,
  `Papers.arxiv_2511_00142.adjoint_transformedDilationOp_comp`,
  `Papers.arxiv_2511_00142.foldr_adjoint_transformedDilationOp_comp`,
  `Papers.arxiv_2511_00142.extended_family_unitary_isometry_and_projection`,
  `Papers.arxiv_2511_00142.extended_family_unitary_of_isOperatorPDKernel`:
  transformed dilation family `W_s = V_s ∘L B_s`, sharp operator chain identities, counterexamples
  to the four misprinted composite formulas, and isometric/projection properties under unitary
  transformations.
* `Papers.arxiv_2511_00142.isCompactOperator_dilationOp_iff`,
  `Papers.arxiv_2511_00142.isCompactOperator_rkhsCovarianceOp_iff`,
  `Papers.arxiv_2511_00142.isCompactOperator_rkhsCovarianceOp_and_tendsto`,
  `Papers.arxiv_2511_00142.isCompactOperator_rkhsCovarianceOp_and_tendsto_of_isOperatorPDKernel`:
  compactness characterization of `V_s` and `V_s V_s^*` via `K(s, s)` and sequential convergence
  in `InducedRKHS`.
* `Papers.arxiv_2511_00142.diagDecayKernel`,
  `Papers.arxiv_2511_00142.posSemidef_diagDecayKernel`,
  `Papers.arxiv_2511_00142.isOperatorPDKernel_diagDecayKernel`,
  `Papers.arxiv_2511_00142.isCompactOperator_rkhsCovarianceOp_diagDecayKernel`,
  `Papers.arxiv_2511_00142.rkhsCovarianceOp_diagDecayKernel_inducedSection`:
  three-dimensional complex diagonal exponential and Gaussian decay matrix kernel example.
* `Papers.arxiv_2511_00142.rationalSymmKernel`,
  `Papers.arxiv_2511_00142.not_posSemidef_rationalSymmKernel`,
  `Papers.arxiv_2511_00142.repairedRationalSymmKernel`,
  `Papers.arxiv_2511_00142.posSemidef_repairedRationalSymmKernel`,
  `Papers.arxiv_2511_00142.isCompactOperator_rkhsCovarianceOp_repairedRationalSymmKernel`:
  two-dimensional real rational symmetric matrix kernel, failure of positive semidefiniteness for
  the printed off-diagonal `(1 + |s - t|^2)⁻¹`, and Pólya-repaired family `ρ / (1 + |s - t|)` for
  `|ρ| ≤ 1`.
* `Papers.arxiv_2511_00142.not_finiteDimensional_l2_nat_complex`,
  `Papers.arxiv_2511_00142.infiniteDimCompactGaussianKernel`,
  `Papers.arxiv_2511_00142.infiniteDimCompactGaussianKernel_joint_witness`,
  `Papers.arxiv_2511_00142.infiniteDimNormalizedGaussianKernel`,
  `Papers.arxiv_2511_00142.infiniteDimNormalizedGaussianKernel_joint_witness`:
  infinite-dimensional non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

* `Hashemi-PAFA-R1.tex`, Section 3 (lines 474–631):
  - Theorem 3.7 (`\label{thm:extended-family}`, lines 474–534): `transformedDilationOp`,
    `transformedRkhsCovOp`, `transformedCovChain`, `norm_transformedDilationOp_sq`,
    `adjoint_transformedDilationOp_inducedSection`, `transformedRkhsCovOp_inducedSection`,
    `foldr_transformedRkhsCovOp_inducedSection`, `fin_foldr_transformedRkhsCovOp_inducedSection`,
    `transformedDilationOp_comp_adjoint_inducedSection`, `adjoint_transformedDilationOp_comp`,
    `foldr_adjoint_transformedDilationOp_comp`,
    `extended_family_unitary_isometry_and_projection`,
    `extended_family_unitary_of_isOperatorPDKernel`.
  - Theorem 3.8 (`\label{thm:compact}`, lines 546–569): `isCompactOperator_dilationOp_iff`,
    `isCompactOperator_rkhsCovarianceOp_iff`, `isCompactOperator_rkhsCovarianceOp_and_tendsto`,
    `isCompactOperator_rkhsCovarianceOp_and_tendsto_of_isOperatorPDKernel`.
  - Example 3.9 (lines 590–611): `diagDecayKernel`, `posSemidef_diagDecayKernel`,
    `isOperatorPDKernel_diagDecayKernel`, `isCompactOperator_diagDecayKernel`,
    `isCompactOperator_rkhsCovarianceOp_diagDecayKernel`,
    `rkhsCovarianceOp_diagDecayKernel_inducedSection`.
  - Example 3.10 (lines 613–630): `rationalSymmKernel`, `rationalSymmKernel_denom_pos`,
    `isHermitian_rationalSymmKernel`, `isCompactOperator_rationalSymmKernel`,
    `tendsto_inv_one_add_abs_atTop`, `tendsto_inv_one_add_abs_sq_atTop`,
    `not_posSemidef_rationalSymmKernel`, `repairedRationalSymmKernel`,
    `posSemidef_repairedRationalSymmKernel`,
    `isCompactOperator_rkhsCovarianceOp_repairedRationalSymmKernel`.

## Formalization Notes

* Section 3, Theorem 3.7 (`\label{thm:extended-family}`, lines 489–506 of `arXiv:2511.00142v1`):
  since $W_s a = \tilde{K}(\cdot, (s, B_s a))$, applying $W_s$ inserts a left factor of $B_s$.
  Four displayed formulas omit or misplace factors of $B$:
  1. Item (3) (eq. 491) writes $\tilde{K}(\cdot, (s, B_s^* K(s, t) b))$ instead of
     $\tilde{K}(\cdot, (s, B_s B_s^* K(s, t) b))$; see `transformedRkhsCovOp_inducedSection` and
     counterexample `exists_transformedRkhsCovOp_printed_ne`.
  2. Item (4) (eqs. 494–497) omits $B_{s_k}$ at each step; see `transformedCovChain`,
     `foldr_transformedRkhsCovOp_inducedSection`, and counterexample
     `exists_foldr_transformedRkhsCovOp_printed_ne`.
  3. Item (5) (eq. 500) writes $\tilde{K}(\cdot, (s', B_{s'}^* K(s, t) B_s b))$ instead of
     $\tilde{K}(\cdot, (s', B_{s'} B_s^* K(s, t) b))$; see
     `transformedDilationOp_comp_adjoint_inducedSection` and counterexample
     `exists_transformedDilationOp_comp_adjoint_printed_ne`.
  4. Item (6b) (eqs. 504–506) writes $B_{s_1}^* K(s_1, t_1) B_{t_1}^* \cdots$ (omitting $B_{s_k}^*$
     for $k \ge 2$ and replacing $B_{t_k}$ by $B_{t_k}^*$) instead of
     $(B_{s_1}^* K(s_1, t_1) B_{t_1}) \cdots (B_{s_n}^* K(s_n, t_n) B_{t_n}) b$; see
     `foldr_adjoint_transformedDilationOp_comp` and counterexample
     `exists_foldr_adjoint_transformedDilationOp_printed_ne`.
* Section 3, Example 3.10 (lines 613–630 of `arXiv:2511.00142v1`): the $2 \times 2$ matrix kernel
  with diagonal $(1 + |s - t|)^{-1}$ and off-diagonal $(1 + |s - t|^2)^{-1}$ is not positive
  semidefinite (`not_posSemidef_rationalSymmKernel`, quadratic form $-8/15 < 0$ at $s_1 = 0,
  s_2 = 2$ with $a_1 = (1, -1), a_2 = (-1, 1)$ because $(1 + d)^{-1} - (1 + d^2)^{-1} < 0$ for
  $d > 1$), so $H_{\tilde{K}}$ and $V_s$ cannot be formed from it verbatim. Replacing the
  off-diagonal entry by $\rho (1 + |s - t|)^{-1}$ with $|\rho| \le 1$ yields a genuine positive
  semidefinite rational decay kernel (`posSemidef_repairedRationalSymmKernel`).
-/

public section

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace
open scoped ComplexOrder ENNReal NNReal Topology lp

namespace Papers.arxiv_2511_00142

/-! ### 1. Transformed Dilation Family -/

section TransformedDilationFamily

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {K : Matrix S S (H →L[𝕜] H)}

/-- Transformed dilation operator `W_s = V_s ∘L B_s : H →L[𝕜] InducedRKHS hK` sending `a : H` to
`inducedSection hK s (B s a)`. -/
noncomputable def transformedDilationOp (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) :
    H →L[𝕜] InducedRKHS hK :=
  dilationOp hK s ∘L B s

/-- Explicit unfolding of `transformedDilationOp` as `dilationOp hK s ∘L B s`. -/
theorem transformedDilationOp_def (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) :
    transformedDilationOp hK B s = dilationOp hK s ∘L B s := by
  rfl

/-- Pointwise evaluation of `transformedDilationOp` on vectors in `H`. -/
@[simp, grind =]
theorem transformedDilationOp_apply (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) (a : H) :
    transformedDilationOp hK B s a = inducedSection hK s (B s a) := by
  rw [transformedDilationOp_def, comp_apply, dilationOp_apply]

/-- Transformed RKHS covariance operator
`W_s ∘L W_s^* : InducedRKHS hK →L[𝕜] InducedRKHS hK`. -/
noncomputable def transformedRkhsCovOp (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) :
    InducedRKHS hK →L[𝕜] InducedRKHS hK :=
  transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint

/-- Explicit unfolding of `transformedRkhsCovOp`. -/
theorem transformedRkhsCovOp_def (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) :
    transformedRkhsCovOp hK B s =
      transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint := by
  rfl

/-- Pointwise action of `transformedRkhsCovOp`. -/
@[grind =]
theorem transformedRkhsCovOp_apply (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S)
    (f : InducedRKHS hK) :
    transformedRkhsCovOp hK B s f =
      transformedDilationOp hK B s ((transformedDilationOp hK B s).adjoint f) := by
  rfl

/-- Inner product of `transformedDilationOp hK B s a` with itself equals
`⟪B s a, K s s (B s a)⟫_𝕜`. -/
theorem inner_transformedDilationOp_self (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S)
    (a : H) :
    ⟪transformedDilationOp hK B s a, transformedDilationOp hK B s a⟫_𝕜 =
      ⟪B s a, K s s (B s a)⟫_𝕜 := by
  rw [transformedDilationOp_apply, inner_inducedSection]

/-- Squared norm identity `‖W_s a‖^2 = re ⟪B_s a, K(s, s) B_s a⟫_𝕜`. -/
theorem norm_transformedDilationOp_sq (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) (a : H) :
    ‖transformedDilationOp hK B s a‖ ^ 2 = RCLike.re ⟪B s a, K s s (B s a)⟫_𝕜 := by
  simp

/-- Action of the adjoint `W_s^*` on canonical induced sections:
`(transformedDilationOp hK B s).adjoint (inducedSection hK t b) = (B s).adjoint (K s t b)`. -/
@[simp]
theorem adjoint_transformedDilationOp_inducedSection (hK : K.PosSemidef) (B : S → H →L[𝕜] H)
    (s t : S) (b : H) :
    (transformedDilationOp hK B s).adjoint (inducedSection hK t b) =
      (B s).adjoint (K s t b) := by
  rw [transformedDilationOp_def, adjoint_comp, comp_apply, adjoint_dilationOp_inducedSection]

/-- Sharp action of `W_s W_s^*` on canonical induced sections:
`transformedRkhsCovOp hK B s (inducedSection hK t b) =
inducedSection hK s (B s ((B s).adjoint (K s t b)))`. -/
@[simp]
theorem transformedRkhsCovOp_inducedSection (hK : K.PosSemidef) (B : S → H →L[𝕜] H)
    (s t : S) (b : H) :
    transformedRkhsCovOp hK B s (inducedSection hK t b) =
      inducedSection hK s (B s ((B s).adjoint (K s t b))) := by
  rw [transformedRkhsCovOp_apply, adjoint_transformedDilationOp_inducedSection,
    transformedDilationOp_apply]

/-- When `B s ∘L (B s).adjoint = (B s).adjoint` (for instance when `B s` is an orthogonal
projection), `transformedRkhsCovOp` simplifies to `inducedSection hK s ((B s).adjoint (K s t b))`.
-/
theorem transformedRkhsCovOp_inducedSection_of_comp_adjoint_eq (hK : K.PosSemidef)
    (B : S → H →L[𝕜] H) {s : S} (hB : B s ∘L (B s).adjoint = (B s).adjoint) (t : S) (b : H) :
    transformedRkhsCovOp hK B s (inducedSection hK t b) =
      inducedSection hK s ((B s).adjoint (K s t b)) := by
  rw [transformedRkhsCovOp_inducedSection, ← comp_apply (B s) (B s).adjoint, hB]

/-- Recursive operator chain `B_{s_0} B_{s_0}^* K(s_0, s_1) ⋯ B_{s_m} B_{s_m}^* K(s_m, t)`
governing iterated compositions `(W_{s_0} W_{s_0}^*) ⋯ (W_{s_m} W_{s_m}^*)`. -/
noncomputable def transformedCovChain (K : Matrix S S (H →L[𝕜] H)) (B : S → H →L[𝕜] H) :
    S → List S → S → H →L[𝕜] H
  | s₀, [], t => B s₀ ∘L (B s₀).adjoint ∘L K s₀ t
  | s₀, s₁ :: ss, t =>
      B s₀ ∘L (B s₀).adjoint ∘L K s₀ s₁ ∘L transformedCovChain K B s₁ ss t

/-- Explicit equation for `transformedCovChain` on the empty list. -/
@[simp, grind =]
theorem transformedCovChain_nil (K : Matrix S S (H →L[𝕜] H)) (B : S → H →L[𝕜] H) (s₀ t : S) :
    transformedCovChain K B s₀ [] t = B s₀ ∘L (B s₀).adjoint ∘L K s₀ t := by
  rfl

/-- Explicit recursive step for `transformedCovChain` on a non-empty tail `s₁ :: ss`. -/
@[simp, grind =]
theorem transformedCovChain_cons (K : Matrix S S (H →L[𝕜] H)) (B : S → H →L[𝕜] H)
    (s₀ s₁ : S) (ss : List S) (t : S) :
    transformedCovChain K B s₀ (s₁ :: ss) t =
      B s₀ ∘L (B s₀).adjoint ∘L K s₀ s₁ ∘L transformedCovChain K B s₁ ss t := by
  rfl

/-- Iterated composition of `transformedRkhsCovOp` along a non-empty list `s₀ :: ss` acting on
`inducedSection hK t b`. -/
theorem foldr_transformedRkhsCovOp_inducedSection (hK : K.PosSemidef) (B : S → H →L[𝕜] H)
    (s₀ : S) (ss : List S) (t : S) (b : H) :
    (s₀ :: ss).foldr (fun u acc ↦ transformedRkhsCovOp hK B u acc) (inducedSection hK t b) =
      inducedSection hK s₀ (transformedCovChain K B s₀ ss t b) := by
  induction ss generalizing s₀ with
  | nil =>
    simp [transformedCovChain_nil]
  | cons s₁ ss ih =>
    simp only [List.foldr_cons, ih s₁, transformedRkhsCovOp_inducedSection,
      transformedCovChain_cons, comp_apply]

/-- `Fin (n + 1)`-indexed iterated composition of `transformedRkhsCovOp` acting on
`inducedSection hK t b`. -/
theorem fin_foldr_transformedRkhsCovOp_inducedSection (hK : K.PosSemidef) (B : S → H →L[𝕜] H)
    {n : ℕ} (s : Fin (n + 1) → S) (t : S) (b : H) :
    (List.ofFn s).foldr (fun u acc ↦ transformedRkhsCovOp hK B u acc) (inducedSection hK t b) =
      inducedSection hK (s 0)
        (transformedCovChain K B (s 0) (List.ofFn fun i : Fin n ↦ s i.succ) t b) := by
  rw [List.ofFn_succ, foldr_transformedRkhsCovOp_inducedSection]

/-- Sharp cross-index composition `(W_{s'} ∘L W_s^*)` acting on canonical induced sections:
`(transformedDilationOp hK B s' ∘L (transformedDilationOp hK B s).adjoint) (inducedSection hK t b)
= inducedSection hK s' (B s' ((B s).adjoint (K s t b)))`. -/
theorem transformedDilationOp_comp_adjoint_inducedSection (hK : K.PosSemidef)
    (B : S → H →L[𝕜] H) (s' s t : S) (b : H) :
    (transformedDilationOp hK B s' ∘L (transformedDilationOp hK B s).adjoint)
        (inducedSection hK t b) =
      inducedSection hK s' (B s' ((B s).adjoint (K s t b))) := by
  rw [comp_apply, adjoint_transformedDilationOp_inducedSection, transformedDilationOp_apply]

/-- Operator factorization `W_s^* ∘L W_t = B_s^* ∘L K(s, t) ∘L B_t`. -/
@[simp]
theorem adjoint_transformedDilationOp_comp (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s t : S) :
    (transformedDilationOp hK B s).adjoint ∘L transformedDilationOp hK B t =
      (B s).adjoint ∘L K s t ∘L B t := by
  ext b
  rw [comp_apply, transformedDilationOp_apply, adjoint_transformedDilationOp_inducedSection,
    comp_apply, comp_apply]

/-- Pointwise evaluation `(W_s^* (W_t b)) = B_s^* (K s t (B t b))`. -/
theorem adjoint_transformedDilationOp_apply (hK : K.PosSemidef) (B : S → H →L[𝕜] H)
    (s t : S) (b : H) :
    (transformedDilationOp hK B s).adjoint (transformedDilationOp hK B t b) =
      (B s).adjoint (K s t (B t b)) := by
  simpa only [comp_apply] using
    DFunLike.congr_fun (adjoint_transformedDilationOp_comp hK B s t) b

/-- Sharp `n`-fold operator product identity
`(W_{s_0}^* W_{t_0}) ⋯ (W_{s_{n-1}}^* W_{t_{n-1}}) =
(B_{s_0}^* K(s_0, t_0) B_{t_0}) ⋯ (B_{s_{n-1}}^* K(s_{n-1}, t_{n-1}) B_{t_{n-1}})`. -/
theorem foldr_adjoint_transformedDilationOp_comp (hK : K.PosSemidef) (B : S → H →L[𝕜] H)
    {n : ℕ} (s t : Fin n → S) :
    (List.ofFn fun k : Fin n ↦
        (transformedDilationOp hK B (s k)).adjoint ∘L transformedDilationOp hK B (t k)).foldr
        (fun A C : H →L[𝕜] H ↦ A ∘L C) (1 : H →L[𝕜] H) =
      (List.ofFn fun k : Fin n ↦ (B (s k)).adjoint ∘L K (s k) (t k) ∘L B (t k)).foldr
        (fun A C : H →L[𝕜] H ↦ A ∘L C) (1 : H →L[𝕜] H) := by
  have hfn : (fun k : Fin n ↦
      (transformedDilationOp hK B (s k)).adjoint ∘L transformedDilationOp hK B (t k)) =
      fun k : Fin n ↦ (B (s k)).adjoint ∘L K (s k) (t k) ∘L B (t k) :=
    funext fun k ↦ adjoint_transformedDilationOp_comp hK B (s k) (t k)
  rw [hfn]

/-- Pointwise `n`-fold operator product identity applied to a vector `b : H`. -/
theorem foldr_adjoint_transformedDilationOp_comp_apply (hK : K.PosSemidef) (B : S → H →L[𝕜] H)
    {n : ℕ} (s t : Fin n → S) (b : H) :
    ((List.ofFn fun k : Fin n ↦
        (transformedDilationOp hK B (s k)).adjoint ∘L transformedDilationOp hK B (t k)).foldr
        (fun A C : H →L[𝕜] H ↦ A ∘L C) (1 : H →L[𝕜] H)) b =
      ((List.ofFn fun k : Fin n ↦ (B (s k)).adjoint ∘L K (s k) (t k) ∘L B (t k)).foldr
        (fun A C : H →L[𝕜] H ↦ A ∘L C) (1 : H →L[𝕜] H)) b :=
  DFunLike.congr_fun (foldr_adjoint_transformedDilationOp_comp hK B s t) b

/-- For every `s : S`, `transformedRkhsCovOp hK B s = W_s ∘L W_s^*` is positive. -/
theorem isPositive_transformedRkhsCovOp (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) :
    (transformedRkhsCovOp hK B s).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (transformedDilationOp hK B s)

/-- For every `s : S`, `transformedRkhsCovOp hK B s = W_s ∘L W_s^*` is self-adjoint. -/
theorem isSelfAdjoint_transformedRkhsCovOp (hK : K.PosSemidef) (B : S → H →L[𝕜] H) (s : S) :
    IsSelfAdjoint (transformedRkhsCovOp hK B s) :=
  (isPositive_transformedRkhsCovOp hK B s).isSelfAdjoint

/-- Under diagonal normalization `K s s = 1` and unitarity `B s ∈ unitary (H →L[𝕜] H)`,
`transformedDilationOp hK B s` preserves norms. -/
theorem norm_transformedDilationOp_of_unitary (hK : K.PosSemidef) {B : S → H →L[𝕜] H}
    (hI : ∀ s, K s s = 1) (hU : ∀ s, B s ∈ unitary (H →L[𝕜] H)) (s : S) (a : H) :
    ‖transformedDilationOp hK B s a‖ = ‖a‖ := by
  have hB : (B s).adjoint ∘L B s = 1 := (Unitary.mem_iff.mp (hU s)).1
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_transformedDilationOp_sq, hI s, one_apply_eq_self, ← adjoint_inner_right (B s),
    ← comp_apply (B s).adjoint (B s), hB, one_apply_eq_self, inner_self_eq_norm_sq]

/-- Under diagonal normalization `∀ s, K s s = 1` and unitarity `∀ s, B s ∈ unitary (H →L[𝕜] H)`,
each `transformedDilationOp hK B s` is an isometry `H → InducedRKHS hK`. -/
theorem isometry_transformedDilationOp_of_unitary (hK : K.PosSemidef) {B : S → H →L[𝕜] H}
    (hI : ∀ s, K s s = 1) (hU : ∀ s, B s ∈ unitary (H →L[𝕜] H)) (s : S) :
    Isometry (transformedDilationOp hK B s) :=
  AddMonoidHomClass.isometry_of_norm (transformedDilationOp hK B s)
    (norm_transformedDilationOp_of_unitary hK hI hU s)

/-- Under diagonal normalization `∀ s, K s s = 1` and unitarity `∀ s, B s ∈ unitary (H →L[𝕜] H)`,
each `transformedRkhsCovOp hK B s = W_s ∘L W_s^*` is idempotent. -/
theorem isIdempotentElem_transformedRkhsCovOp_of_unitary (hK : K.PosSemidef)
    {B : S → H →L[𝕜] H} (hI : ∀ s, K s s = 1) (hU : ∀ s, B s ∈ unitary (H →L[𝕜] H)) (s : S) :
    IsIdempotentElem (transformedRkhsCovOp hK B s) := by
  have hB : (B s).adjoint ∘L B s = 1 := (Unitary.mem_iff.mp (hU s)).1
  have hWW : (transformedDilationOp hK B s).adjoint ∘L transformedDilationOp hK B s = 1 := by
    rw [adjoint_transformedDilationOp_comp, hI s]
    calc (B s).adjoint ∘L (1 : H →L[𝕜] H) ∘L B s
        = (B s).adjoint ∘L B s := by ext x; simp
      _ = 1 := hB
  change (transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint) ∘L
      (transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint) =
    transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint
  calc (transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint) ∘L
        (transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint)
      = transformedDilationOp hK B s ∘L
          ((transformedDilationOp hK B s).adjoint ∘L transformedDilationOp hK B s) ∘L
          (transformedDilationOp hK B s).adjoint := by
        ext f; rfl
    _ = transformedDilationOp hK B s ∘L (1 : H →L[𝕜] H) ∘L
          (transformedDilationOp hK B s).adjoint := by
        rw [hWW]
    _ = transformedDilationOp hK B s ∘L (transformedDilationOp hK B s).adjoint := by
        ext f; simp

/-- **Extended dilation family unitary isometry and projection theorem**: if `∀ s, K s s = 1` and
`∀ s, B s ∈ unitary (H →L[𝕜] H)`, then `W_s` is an isometry and `W_s W_s^*` is a self-adjoint
idempotent projection on `InducedRKHS hK`. -/
theorem extended_family_unitary_isometry_and_projection (hK : K.PosSemidef)
    {B : S → H →L[𝕜] H} (hI : ∀ s, K s s = 1) (hU : ∀ s, B s ∈ unitary (H →L[𝕜] H)) (s : S) :
    Isometry (transformedDilationOp hK B s) ∧
      IsSelfAdjoint (transformedRkhsCovOp hK B s) ∧
      IsIdempotentElem (transformedRkhsCovOp hK B s) :=
  ⟨isometry_transformedDilationOp_of_unitary hK hI hU s,
    isSelfAdjoint_transformedRkhsCovOp hK B s,
    isIdempotentElem_transformedRkhsCovOp_of_unitary hK hI hU s⟩

end TransformedDilationFamily

/-- Complex `IsOperatorPDKernel` specialization of the extended unitary isometry and projection
theorem. -/
theorem extended_family_unitary_of_isOperatorPDKernel {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : S → S → (H →L[ℂ] H)}
    (hK : IsOperatorPDKernel K) {B : S → H →L[ℂ] H} (hI : ∀ s, K s s = 1)
    (hU : ∀ s, B s ∈ unitary (H →L[ℂ] H)) (s : S) :
    Isometry (transformedDilationOp (isOperatorPDKernel_iff_posSemidef.mp hK) B s) ∧
      IsSelfAdjoint (transformedRkhsCovOp (isOperatorPDKernel_iff_posSemidef.mp hK) B s) ∧
      IsIdempotentElem (transformedRkhsCovOp (isOperatorPDKernel_iff_posSemidef.mp hK) B s) :=
  extended_family_unitary_isometry_and_projection
    (isOperatorPDKernel_iff_posSemidef.mp hK) hI hU s

/-! ### 2. Counterexamples to the Misprinted Composite Formulas -/

section TransformedFamilyCounterexamples

private theorem posSemidef_const_id_complex (S : Type*) :
    (Matrix.of fun _ _ : S ↦ (1 : ℂ →L[ℂ] ℂ)).PosSemidef := by
  rw [← isOperatorPDKernel_iff_posSemidef, isOperatorPDKernel_iff]
  intro n _ a
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ⟪a i, (1 : ℂ →L[ℂ] ℂ) (a j)⟫_ℂ) =
      star (∑ i : Fin n, a i) * (∑ j : Fin n, a j) := by
    simp only [one_apply_eq_self, RCLike.inner_apply, RCLike.star_def, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum]
  exact star_mul_self_nonneg (∑ i : Fin n, a i)

private theorem adjoint_smul_one_complex (c : ℂ) :
    (c • (1 : ℂ →L[ℂ] ℂ)).adjoint = star c • (1 : ℂ →L[ℂ] ℂ) := by
  rw [map_smulₛₗ, RCLike.star_def, adjoint_one]

/-- Counterexample to the printed formula `W_s W_s^* \tilde{K}(·, (t, b)) =
\tilde{K}(·, (s, B_s^* K(s, t) b))`: on `S = Unit`, `H = ℂ`, `K _ _ = 1`, `B _ = (2 : ℂ) • 1`,
evaluating both sides at `((), 1)` yields `4 ≠ 2`. -/
theorem exists_transformedRkhsCovOp_printed_ne :
    ∃ (K : Matrix Unit Unit (ℂ →L[ℂ] ℂ)) (hK : K.PosSemidef) (B : Unit → ℂ →L[ℂ] ℂ),
      transformedRkhsCovOp hK B () (inducedSection hK () 1) ≠
        inducedSection hK () ((B ()).adjoint (K () () 1)) := by
  let K : Matrix Unit Unit (ℂ →L[ℂ] ℂ) := Matrix.of fun _ _ ↦ 1
  have hK : K.PosSemidef := posSemidef_const_id_complex Unit
  let B : Unit → ℂ →L[ℂ] ℂ := fun _ ↦ (2 : ℂ) • 1
  refine ⟨K, hK, B, fun h ↦ ?_⟩
  have heval := congrArg (fun f : InducedRKHS hK ↦ f ((), 1)) h
  simp only [transformedRkhsCovOp_inducedSection, inducedSection_eval, K, B, Matrix.of_apply,
    adjoint_smul_one_complex, smul_apply, one_apply_eq_self, RCLike.inner_apply, map_one,
    smul_eq_mul] at heval
  norm_num at heval

/-- Counterexample to the printed `n`-step chain omitting `B_{s_k}`: for a 2-step list `[(), ()]`
on `S = Unit`, `H = ℂ`, `K _ _ = 1`, `B _ = (2 : ℂ) • 1`, the actual iterated action evaluates to
`16` whereas the chain `(B ())^* K(() , ()) (B ())^* K((), ()) 1` evaluates to `4`. -/
theorem exists_foldr_transformedRkhsCovOp_printed_ne :
    ∃ (K : Matrix Unit Unit (ℂ →L[ℂ] ℂ)) (hK : K.PosSemidef) (B : Unit → ℂ →L[ℂ] ℂ),
      ([(), ()] : List Unit).foldr (fun u acc ↦ transformedRkhsCovOp hK B u acc)
          (inducedSection hK () 1) ≠
        inducedSection hK () ((B ()).adjoint (K () () ((B ()).adjoint (K () () 1)))) := by
  let K : Matrix Unit Unit (ℂ →L[ℂ] ℂ) := Matrix.of fun _ _ ↦ 1
  have hK : K.PosSemidef := posSemidef_const_id_complex Unit
  let B : Unit → ℂ →L[ℂ] ℂ := fun _ ↦ (2 : ℂ) • 1
  refine ⟨K, hK, B, fun h ↦ ?_⟩
  have heval := congrArg (fun f : InducedRKHS hK ↦ f ((), 1)) h
  simp only [foldr_transformedRkhsCovOp_inducedSection, transformedCovChain_cons,
    transformedCovChain_nil, comp_apply, inducedSection_eval, K, B, Matrix.of_apply,
    adjoint_smul_one_complex, smul_apply, one_apply_eq_self, RCLike.inner_apply, map_one,
    smul_eq_mul] at heval
  norm_num at heval

/-- Counterexample to the printed cross-index formula
`W_{s'} W_s^* \tilde{K}(·, (t, b)) = \tilde{K}(·, (s', B_{s'}^* K(s, t) B_s b))`: on `S = Fin 2`,
`H = ℂ`, `K _ _ = 1`, `B 0 = 2 • 1`, `B 1 = I • 1`, `s' = 1`, `s = 0`, `t = 0`, `b = 1`,
evaluating at `(0, 1)` yields `2 * I ≠ -2 * I`. -/
theorem exists_transformedDilationOp_comp_adjoint_printed_ne :
    ∃ (K : Matrix (Fin 2) (Fin 2) (ℂ →L[ℂ] ℂ)) (hK : K.PosSemidef)
      (B : Fin 2 → ℂ →L[ℂ] ℂ),
      (transformedDilationOp hK B 1 ∘L (transformedDilationOp hK B 0).adjoint)
          (inducedSection hK 0 1) ≠
        inducedSection hK 1 ((B 1).adjoint (K 0 0 (B 0 1))) := by
  let K : Matrix (Fin 2) (Fin 2) (ℂ →L[ℂ] ℂ) := Matrix.of fun _ _ ↦ 1
  have hK : K.PosSemidef := posSemidef_const_id_complex (Fin 2)
  let B : Fin 2 → ℂ →L[ℂ] ℂ := ![((2 : ℂ) • 1), (Complex.I • 1)]
  refine ⟨K, hK, B, fun h ↦ ?_⟩
  have heval := congrArg (fun f : InducedRKHS hK ↦ f (0, 1)) h
  simp only [transformedDilationOp_comp_adjoint_inducedSection, inducedSection_eval, K, B,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, adjoint_smul_one_complex,
    smul_apply, one_apply_eq_self, RCLike.inner_apply, map_one, smul_eq_mul, RCLike.star_def,
    Complex.conj_I] at heval
  norm_num [Complex.ext_iff] at heval

/-- Counterexample to the printed 2-step product formula
`(W_{s_0}^* W_{t_0})(W_{s_1}^* W_{t_1}) b = B_{s_0}^* K(s_0, t_0) B_{t_0}^* K(s_1, t_1) B_{t_1} b`
on `S = Fin 2`, `H = ℂ`, `K _ _ = 1`, `B 0 = 1`, `B 1 = 2 • 1`, `s = ![0, 1]`, `t = ![0, 1]`,
`b = 1`: the left-hand side equals `4` while the printed right-hand side equals `2`. -/
theorem exists_foldr_adjoint_transformedDilationOp_printed_ne :
    ∃ (K : Matrix (Fin 2) (Fin 2) (ℂ →L[ℂ] ℂ)) (hK : K.PosSemidef)
      (B : Fin 2 → ℂ →L[ℂ] ℂ),
      let s : Fin 2 → Fin 2 := ![0, 1]
      let t : Fin 2 → Fin 2 := ![0, 1]
      ((List.ofFn fun k : Fin 2 ↦
          (transformedDilationOp hK B (s k)).adjoint ∘L transformedDilationOp hK B (t k)).foldr
          (fun A C : ℂ →L[ℂ] ℂ ↦ A ∘L C) (1 : ℂ →L[ℂ] ℂ)) (1 : ℂ) ≠
        (B (s 0)).adjoint (K (s 0) (t 0) ((B (t 0)).adjoint (K (s 1) (t 1) (B (t 1) 1)))) := by
  let K : Matrix (Fin 2) (Fin 2) (ℂ →L[ℂ] ℂ) := Matrix.of fun _ _ ↦ 1
  have hK : K.PosSemidef := posSemidef_const_id_complex (Fin 2)
  let B : Fin 2 → ℂ →L[ℂ] ℂ := ![1, ((2 : ℂ) • 1)]
  refine ⟨K, hK, B, ?_⟩
  dsimp only
  rw [foldr_adjoint_transformedDilationOp_comp_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.succ_zero_eq_one, comp_apply, K, B, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, adjoint_one, adjoint_smul_one_complex, smul_apply, one_apply_eq_self,
    smul_eq_mul]
  norm_num

end TransformedFamilyCounterexamples

/-! ### 3. Compactness of RKHS Covariance Operators -/

section Compactness

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {K : Matrix S S (H →L[𝕜] H)}

private theorem tendsto_sq_nnreal_zero_iff {f : ℕ → ℝ≥0} :
    Tendsto (fun n ↦ f n ^ 2) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  constructor
  · intro h
    have hsqrt : Tendsto (fun n ↦ Real.sqrt ((f n ^ 2 : ℝ≥0) : ℝ)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (NNReal.tendsto_coe.mpr h)
    rw [Real.sqrt_zero] at hsqrt
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    refine hsqrt.congr fun n ↦ ?_
    rw [NNReal.coe_pow, Real.sqrt_sq (f n).coe_nonneg]
  · intro h
    simpa using h.pow 2

/-- Sharp compactness characterization of the dilation operator `V_s`:
`IsCompactOperator (dilationOp hK s)` holds if and only if `IsCompactOperator (K s s)`. -/
theorem isCompactOperator_dilationOp_iff (hK : K.PosSemidef) (s : S) :
    IsCompactOperator (dilationOp hK s) ↔ IsCompactOperator (K s s) := by
  rw [isCompactOperator_iff_tendsto_singularValue, isCompactOperator_iff_tendsto_singularValue,
    ← adjoint_dilationOp_comp_dilationOp hK s s]
  have hsq : ((dilationOp hK s).adjoint ∘L dilationOp hK s).singularValue =
      fun n ↦ (dilationOp hK s).singularValue n ^ 2 :=
    funext (singularValue_adjoint_comp_self (dilationOp hK s))
  rw [hsq, tendsto_sq_nnreal_zero_iff]

/-- Sharp compactness characterization of the RKHS covariance operator `V_s V_s^*`:
`IsCompactOperator (rkhsCovarianceOp hK s)` holds if and only if `IsCompactOperator (K s s)`. -/
theorem isCompactOperator_rkhsCovarianceOp_iff (hK : K.PosSemidef) (s : S) :
    IsCompactOperator (rkhsCovarianceOp hK s) ↔ IsCompactOperator (K s s) := by
  rw [rkhsCovarianceOp_def, isCompactOperator_iff_tendsto_singularValue,
    ← isCompactOperator_dilationOp_iff hK s, isCompactOperator_iff_tendsto_singularValue]
  have hsq : (dilationOp hK s ∘L (dilationOp hK s).adjoint).singularValue =
      fun n ↦ (dilationOp hK s).singularValue n ^ 2 :=
    funext (singularValue_self_comp_adjoint (dilationOp hK s))
  rw [hsq, tendsto_sq_nnreal_zero_iff]

/-- Sequential convergence of `V_s V_s^* \tilde{K}(·, (t, a_n))` in `InducedRKHS hK` whenever
`a_n → a₀` in `H`. -/
theorem tendsto_rkhsCovarianceOp_inducedSection (hK : K.PosSemidef) (s t : S)
    {a : ℕ → H} {a₀ : H} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ rkhsCovarianceOp hK s (inducedSection hK t (a n))) atTop
      (𝓝 (rkhsCovarianceOp hK s (inducedSection hK t a₀))) := by
  simp_rw [rkhsCovarianceOp_inducedSection, ← dilationOp_apply]
  exact ((dilationOp hK s).continuous.tendsto (K s t a₀)).comp
    (((K s t).continuous.tendsto a₀).comp ha)

/-- **Compactness of RKHS covariance operators**: if every `K s t` is a compact operator on `H`,
then every `rkhsCovarianceOp hK s = V_s V_s^*` is compact on `InducedRKHS hK`, and for any
sequence `a_n → a₀` in `H` and any `s, t : S`,
`rkhsCovarianceOp hK s (inducedSection hK t (a n))` converges to
`rkhsCovarianceOp hK s (inducedSection hK t a₀)` in `InducedRKHS hK`. -/
theorem isCompactOperator_rkhsCovarianceOp_and_tendsto (hK : K.PosSemidef)
    (hcomp : ∀ s t : S, IsCompactOperator (K s t)) :
    (∀ s : S, IsCompactOperator (rkhsCovarianceOp hK s)) ∧
      ∀ (s t : S) (a : ℕ → H) (a₀ : H), Tendsto a atTop (𝓝 a₀) →
        Tendsto (fun n ↦ rkhsCovarianceOp hK s (inducedSection hK t (a n))) atTop
          (𝓝 (rkhsCovarianceOp hK s (inducedSection hK t a₀))) :=
  ⟨fun s ↦ (isCompactOperator_rkhsCovarianceOp_iff hK s).mpr (hcomp s s),
    fun s t _ _ ha ↦ tendsto_rkhsCovarianceOp_inducedSection hK s t ha⟩

end Compactness

/-- Complex `IsOperatorPDKernel` specialization of compactness and sequential convergence of
`rkhsCovarianceOp`. -/
theorem isCompactOperator_rkhsCovarianceOp_and_tendsto_of_isOperatorPDKernel {S H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : S → S → (H →L[ℂ] H)} (hK : IsOperatorPDKernel K)
    (hcomp : ∀ s t : S, IsCompactOperator (K s t)) :
    (∀ s : S, IsCompactOperator (rkhsCovarianceOp (isOperatorPDKernel_iff_posSemidef.mp hK) s)) ∧
      ∀ (s t : S) (a : ℕ → H) (a₀ : H), Tendsto a atTop (𝓝 a₀) →
        Tendsto (fun n ↦ rkhsCovarianceOp (isOperatorPDKernel_iff_posSemidef.mp hK) s
          (inducedSection (isOperatorPDKernel_iff_posSemidef.mp hK) t (a n))) atTop
          (𝓝 (rkhsCovarianceOp (isOperatorPDKernel_iff_posSemidef.mp hK) s
            (inducedSection (isOperatorPDKernel_iff_posSemidef.mp hK) t a₀))) :=
  isCompactOperator_rkhsCovarianceOp_and_tendsto (isOperatorPDKernel_iff_posSemidef.mp hK) hcomp

/-! ### 4. Diagonal Exponential and Gaussian Matrix Kernel on `ℂ³` -/

section DiagDecayExample

private noncomputable def diagDecayCoordMap (s t : ℝ) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi ![
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0,
    (Real.exp (-|s - t|) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1,
    (Real.exp (-|s - t| ^ 2) : ℂ) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2]

/-- Three-dimensional diagonal exponential and Gaussian decay operator-valued kernel on
`EuclideanSpace ℂ (Fin 3)` sending `a = (a₀, a₁, a₂)` at `(s, t)` to
`(a₀, exp(-|s - t|) a₁, exp(-|s - t|²) a₂)`. -/
noncomputable def diagDecayKernel :
    Matrix ℝ ℝ (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  Matrix.of fun s t ↦
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap ∘L
      diagDecayCoordMap s t ∘L
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).toContinuousLinearMap

/-- Explicit vector formula for `diagDecayKernel s t a`. -/
theorem diagDecayKernel_def (s t : ℝ) (a : EuclideanSpace ℂ (Fin 3)) :
    diagDecayKernel s t a =
      WithLp.toLp 2 ![a 0, (Real.exp (-|s - t|) : ℂ) * a 1,
        (Real.exp (-|s - t| ^ 2) : ℂ) * a 2] := by
  ext i
  fin_cases i <;> simp [diagDecayKernel, diagDecayCoordMap]

/-- First coordinate of `diagDecayKernel s t a`. -/
@[simp, grind =]
theorem diagDecayKernel_apply_zero (s t : ℝ) (a : EuclideanSpace ℂ (Fin 3)) :
    diagDecayKernel s t a 0 = a 0 := by
  rw [diagDecayKernel_def]
  rfl

/-- Second coordinate of `diagDecayKernel s t a`. -/
@[simp, grind =]
theorem diagDecayKernel_apply_one (s t : ℝ) (a : EuclideanSpace ℂ (Fin 3)) :
    diagDecayKernel s t a 1 = (Real.exp (-|s - t|) : ℂ) * a 1 := by
  rw [diagDecayKernel_def]
  rfl

/-- Third coordinate of `diagDecayKernel s t a`. -/
@[simp, grind =]
theorem diagDecayKernel_apply_two (s t : ℝ) (a : EuclideanSpace ℂ (Fin 3)) :
    diagDecayKernel s t a 2 = (Real.exp (-|s - t| ^ 2) : ℂ) * a 2 := by
  rw [diagDecayKernel_def]
  rfl

private theorem posSemidef_exp_neg_abs_sub :
    Matrix.PosSemidef (fun s t : ℝ ↦ (Real.exp (-|s - t|) : ℂ)) :=
  TauCeti.isPositiveDefiniteSub_exp_neg_abs.posSemidef

private theorem posSemidef_exp_neg_abs_sq_sub :
    Matrix.PosSemidef (fun s t : ℝ ↦ (Real.exp (-|s - t| ^ 2) : ℂ)) := by
  have h := TauCeti.posSemidef_cexp_neg_sq_norm (V := ℝ)
  refine (show (fun s t : ℝ ↦ Complex.exp (-(‖s - t‖ ^ 2 : ℝ))) =
      fun s t : ℝ ↦ (Real.exp (-|s - t| ^ 2) : ℂ) from ?_) ▸ h
  ext s t
  rw [Complex.ofReal_exp, Real.norm_eq_abs, Complex.ofReal_neg, Complex.ofReal_pow]

/-- `diagDecayKernel` is an operator-valued positive definite kernel on
`EuclideanSpace ℂ (Fin 3)`. -/
theorem isOperatorPDKernel_diagDecayKernel :
    IsOperatorPDKernel (fun s t : ℝ ↦ diagDecayKernel s t) := by
  rw [isOperatorPDKernel_iff]
  intro n s a
  have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (a i 0) * 1 * a j 0 :=
    (TauCeti.posSemidef_iff_finite_sum.mp (TauCeti.posSemidef_const_one (R := ℂ))).2
      s (fun i ↦ a i 0)
  have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      star (a i 1) * (Real.exp (-|s i - s j|) : ℂ) * a j 1 :=
    (TauCeti.posSemidef_iff_finite_sum.mp posSemidef_exp_neg_abs_sub).2 s (fun i ↦ a i 1)
  have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      star (a i 2) * (Real.exp (-|s i - s j| ^ 2) : ℂ) * a j 2 :=
    (TauCeti.posSemidef_iff_finite_sum.mp posSemidef_exp_neg_abs_sq_sub).2 s (fun i ↦ a i 2)
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ⟪a i, diagDecayKernel (s i) (s j) (a j)⟫_ℂ) =
      (∑ i : Fin n, ∑ j : Fin n, star (a i 0) * 1 * a j 0) +
        (∑ i : Fin n, ∑ j : Fin n, star (a i 1) * (Real.exp (-|s i - s j|) : ℂ) * a j 1) +
        (∑ i : Fin n, ∑ j : Fin n, star (a i 2) * (Real.exp (-|s i - s j| ^ 2) : ℂ) * a j 2) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, diagDecayKernel_apply_zero,
      diagDecayKernel_apply_one, diagDecayKernel_apply_two, RCLike.inner_apply, RCLike.star_def,
      Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact add_nonneg (add_nonneg h0 h1) h2

/-- `diagDecayKernel` is positive semidefinite as an operator-valued matrix kernel. -/
theorem posSemidef_diagDecayKernel : diagDecayKernel.PosSemidef :=
  isOperatorPDKernel_iff_posSemidef.mp isOperatorPDKernel_diagDecayKernel

/-- Every operator `diagDecayKernel s t` on `EuclideanSpace ℂ (Fin 3)` is compact. -/
theorem isCompactOperator_diagDecayKernel (s t : ℝ) :
    IsCompactOperator (diagDecayKernel s t) :=
  isCompactOperator_of_locallyCompactSpace_dom (diagDecayKernel s t)

/-- Every RKHS covariance operator `rkhsCovarianceOp posSemidef_diagDecayKernel s` is compact. -/
theorem isCompactOperator_rkhsCovarianceOp_diagDecayKernel (s : ℝ) :
    IsCompactOperator (rkhsCovarianceOp posSemidef_diagDecayKernel s) :=
  (isCompactOperator_rkhsCovarianceOp_iff posSemidef_diagDecayKernel s).mpr
    (isCompactOperator_diagDecayKernel s s)

/-- Explicit coordinate action of `rkhsCovarianceOp` for `diagDecayKernel` on canonical induced
sections: `V_s V_s^* \tilde{K}(·, (t, a)) =
\tilde{K}(·, (s, (a₀, exp(-|s - t|) a₁, exp(-|s - t|²) a₂)))`. -/
theorem rkhsCovarianceOp_diagDecayKernel_inducedSection (s t : ℝ)
    (a : EuclideanSpace ℂ (Fin 3)) :
    rkhsCovarianceOp posSemidef_diagDecayKernel s
        (inducedSection posSemidef_diagDecayKernel t a) =
      inducedSection posSemidef_diagDecayKernel s
        (WithLp.toLp 2 ![a 0, (Real.exp (-|s - t|) : ℂ) * a 1,
          (Real.exp (-|s - t| ^ 2) : ℂ) * a 2]) := by
  rw [rkhsCovarianceOp_inducedSection, diagDecayKernel_def]

end DiagDecayExample

/-! ### 5. Rational Symmetric Matrix Kernel on `ℝ²` and Pólya-Repaired Family -/

section RationalSymmExample

/-- Strict positivity of both rational denominators `1 + |s - t|` and `1 + |s - t| ^ 2` for all
`s, t : ℝ`, ensuring the entries of `rationalSymmKernel` never divide by zero. -/
theorem rationalSymmKernel_denom_pos (s t : ℝ) :
    0 < 1 + |s - t| ∧ 0 < 1 + |s - t| ^ 2 :=
  ⟨by positivity, by positivity⟩

private noncomputable def rationalLinearEntryMap (α β : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  ContinuousLinearMap.pi ![α • p₀ + β • p₁, β • p₀ + α • p₁]

/-- Two-dimensional symmetric rational matrix kernel on `EuclideanSpace ℝ (Fin 2)` sending
`a = (a₀, a₁)` at `(s, t)` to
`(a₀ / (1 + |s - t|) + a₁ / (1 + |s - t|²), a₀ / (1 + |s - t|²) + a₁ / (1 + |s - t|))`. -/
noncomputable def rationalSymmKernel :
    Matrix ℝ ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Matrix.of fun s t ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
      rationalLinearEntryMap (1 + |s - t|)⁻¹ (1 + |s - t| ^ 2)⁻¹ ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

/-- Explicit vector formula for `rationalSymmKernel s t a`. -/
theorem rationalSymmKernel_def (s t : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    rationalSymmKernel s t a =
      WithLp.toLp 2
        ![a 0 / (1 + |s - t|) + a 1 / (1 + |s - t| ^ 2),
          a 0 / (1 + |s - t| ^ 2) + a 1 / (1 + |s - t|)] := by
  ext i
  fin_cases i <;>
    simp [rationalSymmKernel, rationalLinearEntryMap, div_eq_inv_mul]

/-- First coordinate of `rationalSymmKernel s t a`. -/
@[simp, grind =]
theorem rationalSymmKernel_apply_zero (s t : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    rationalSymmKernel s t a 0 = a 0 / (1 + |s - t|) + a 1 / (1 + |s - t| ^ 2) := by
  rw [rationalSymmKernel_def]
  rfl

/-- Second coordinate of `rationalSymmKernel s t a`. -/
@[simp, grind =]
theorem rationalSymmKernel_apply_one (s t : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    rationalSymmKernel s t a 1 = a 0 / (1 + |s - t| ^ 2) + a 1 / (1 + |s - t|) := by
  rw [rationalSymmKernel_def]
  rfl

/-- Each operator `rationalSymmKernel s t` is self-adjoint on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSelfAdjoint_rationalSymmKernel_apply (s t : ℝ) :
    IsSelfAdjoint (rationalSymmKernel s t) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro a b
  simp only [coe_coe, PiLp.inner_apply, Fin.sum_univ_two, rationalSymmKernel_apply_zero,
    rationalSymmKernel_apply_one, RCLike.inner_apply, conj_trivial, div_eq_mul_inv]
  ring

/-- `rationalSymmKernel` is Hermitian (`(rationalSymmKernel t s).adjoint = rationalSymmKernel s t`).
-/
theorem isHermitian_rationalSymmKernel : rationalSymmKernel.IsHermitian := by
  refine Matrix.ext fun s t ↦ ContinuousLinearMap.ext fun b ↦ ?_
  rw [Matrix.conjTranspose_apply, star_eq_adjoint,
    (isSelfAdjoint_rationalSymmKernel_apply t s).adjoint_eq]
  have habs : |t - s| = |s - t| := abs_sub_comm t s
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [habs]

/-- Every operator `rationalSymmKernel s t` on `EuclideanSpace ℝ (Fin 2)` is compact. -/
theorem isCompactOperator_rationalSymmKernel (s t : ℝ) :
    IsCompactOperator (rationalSymmKernel s t) :=
  isCompactOperator_of_locallyCompactSpace_dom (rationalSymmKernel s t)

/-- Asymptotic decay `(1 + |d|)⁻¹ → 0` as `d → +∞`. -/
theorem tendsto_inv_one_add_abs_atTop :
    Tendsto (fun d : ℝ ↦ (1 + |d|)⁻¹) atTop (𝓝 0) := by
  refine Tendsto.inv_tendsto_atTop ?_
  exact tendsto_const_nhds.add_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)

/-- Asymptotic decay `(1 + |d| ^ 2)⁻¹ → 0` as `d → +∞`. -/
theorem tendsto_inv_one_add_abs_sq_atTop :
    Tendsto (fun d : ℝ ↦ (1 + |d| ^ 2)⁻¹) atTop (𝓝 0) := by
  refine Tendsto.inv_tendsto_atTop ?_
  simp_rw [sq_abs]
  exact tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))

/-- The printed two-dimensional rational kernel `rationalSymmKernel` is **not** positive
semidefinite: at `s = ![0, 2]` and `a = ![(1, -1), (-1, 1)]`, its finite quadratic sum equals
`-8 / 15 < 0`. -/
theorem not_posSemidef_rationalSymmKernel : ¬ rationalSymmKernel.PosSemidef := by
  intro hpsd
  have hfin := (posSemidef_iff_isHermitian_and_fin_sum.mp hpsd).2
    2 ![0, 2] ![WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![-1, 1]]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
    rationalSymmKernel_apply_zero, rationalSymmKernel_apply_one, WithLp.ofLp_toLp,
    RCLike.inner_apply, RCLike.re_to_real] at hfin
  norm_num at hfin

private theorem convexOn_Ici_inv_one_add :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (1 + t)⁻¹) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
  have hy1 : 0 < 1 + y := by linarith [Set.mem_Ici.mp hy]
  have hxy1 : 0 < 1 + (a * x + b * y) := by
    nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  simp only [smul_eq_mul]
  rw [← sub_nonneg]
  have hident :
      a * (1 + x)⁻¹ + b * (1 + y)⁻¹ - (1 + (a * x + b * y))⁻¹ =
        a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
    have hab' : b = 1 - a := by linarith
    field_simp [hx1.ne', hy1.ne', hxy1.ne']
    subst hab'
    ring
  rw [hident]
  positivity

/-- The scalar rational decay kernel `(s, t) ↦ (1 + |s - t|)⁻¹` on `ℝ` is positive semidefinite,
via Pólya's convexity criterion. -/
theorem posSemidef_inv_one_add_abs_sub :
    Matrix.PosSemidef (fun s t : ℝ ↦ (1 + |s - t|)⁻¹) := by
  let F : ℝ → ℝ := fun t ↦ (1 + |t|)⁻¹
  have hEven : Function.Even F := fun t ↦ by simp [F]
  have hNonneg : ∀ t ≥ 0, 0 ≤ F t := fun t _ ↦ by dsimp [F]; positivity
  have hBdd : BddAbove (F '' Set.Ici 0) := ⟨1, by
    rintro _ ⟨t, _, rfl⟩
    dsimp [F]
    exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])⟩
  have hCvx : ConvexOn ℝ (Set.Ici 0) F :=
    convexOn_Ici_inv_one_add.congr fun t ht ↦ by simp [F, abs_of_nonneg ht]
  have hPD_C := (TauCeti.isPositiveDefiniteSub_of_polya hEven hNonneg hBdd hCvx).posSemidef
  exact (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).mp hPD_C

/-- Pólya-repaired two-dimensional symmetric rational decay kernel on `EuclideanSpace ℝ (Fin 2)`
with diagonal `(1 + |s - t|)⁻¹` and off-diagonal `ρ / (1 + |s - t|)`. -/
noncomputable def repairedRationalSymmKernel (ρ : ℝ) :
    Matrix ℝ ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Matrix.of fun s t ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
      rationalLinearEntryMap (1 + |s - t|)⁻¹ (ρ / (1 + |s - t|)) ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

/-- Explicit vector formula for `repairedRationalSymmKernel ρ s t a`. -/
theorem repairedRationalSymmKernel_def (ρ s t : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    repairedRationalSymmKernel ρ s t a =
      WithLp.toLp 2
        ![a 0 / (1 + |s - t|) + ρ * a 1 / (1 + |s - t|),
          ρ * a 0 / (1 + |s - t|) + a 1 / (1 + |s - t|)] := by
  ext i
  fin_cases i <;>
    simp [repairedRationalSymmKernel, rationalLinearEntryMap, div_eq_inv_mul, mul_assoc,
      mul_left_comm]

/-- First coordinate of `repairedRationalSymmKernel ρ s t a`. -/
@[simp, grind =]
theorem repairedRationalSymmKernel_apply_zero (ρ s t : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    repairedRationalSymmKernel ρ s t a 0 =
      a 0 / (1 + |s - t|) + ρ * a 1 / (1 + |s - t|) := by
  rw [repairedRationalSymmKernel_def]
  rfl

/-- Second coordinate of `repairedRationalSymmKernel ρ s t a`. -/
@[simp, grind =]
theorem repairedRationalSymmKernel_apply_one (ρ s t : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    repairedRationalSymmKernel ρ s t a 1 =
      ρ * a 0 / (1 + |s - t|) + a 1 / (1 + |s - t|) := by
  rw [repairedRationalSymmKernel_def]
  rfl

/-- For every `|ρ| ≤ 1`, `repairedRationalSymmKernel ρ` is positive semidefinite on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem posSemidef_repairedRationalSymmKernel {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (repairedRationalSymmKernel ρ).PosSemidef := by
  rw [posSemidef_iff_isHermitian_and_fin_sum]
  refine ⟨?_, fun n s a ↦ ?_⟩
  · refine Matrix.ext fun s t ↦ ContinuousLinearMap.ext fun b ↦ ?_
    have hsa : IsSelfAdjoint (repairedRationalSymmKernel ρ t s) := by
      rw [isSelfAdjoint_iff_isSymmetric]
      intro x y
      simp only [coe_coe, PiLp.inner_apply, Fin.sum_univ_two, repairedRationalSymmKernel_apply_zero,
        repairedRationalSymmKernel_apply_one, RCLike.inner_apply, conj_trivial, div_eq_mul_inv]
      ring
    rw [Matrix.conjTranspose_apply, star_eq_adjoint, hsa.adjoint_eq]
    have habs : |t - s| = |s - t| := abs_sub_comm t s
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [habs]
  · have h1p : 0 ≤ 1 + ρ := by linarith [(abs_le.mp hρ).1]
    have h1m : 0 ≤ 1 - ρ := by linarith [(abs_le.mp hρ).2]
    have hplus :=
      (TauCeti.posSemidef_iff_finite_sum.mp posSemidef_inv_one_add_abs_sub).2 s
        (fun i ↦ a i 0 + a i 1)
    have hminus :=
      (TauCeti.posSemidef_iff_finite_sum.mp posSemidef_inv_one_add_abs_sub).2 s
        (fun i ↦ a i 0 - a i 1)
    have hdecomp :
        RCLike.re (∑ i : Fin n, ∑ j : Fin n,
          ⟪a i, repairedRationalSymmKernel ρ (s i) (s j) (a j)⟫_ℝ) =
          ((1 + ρ) / 2) *
            (∑ i : Fin n, ∑ j : Fin n,
              star (a i 0 + a i 1) * (1 + |s i - s j|)⁻¹ * (a j 0 + a j 1)) +
          ((1 - ρ) / 2) *
            (∑ i : Fin n, ∑ j : Fin n,
              star (a i 0 - a i 1) * (1 + |s i - s j|)⁻¹ * (a j 0 - a j 1)) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, repairedRationalSymmKernel_apply_zero,
        repairedRationalSymmKernel_apply_one, RCLike.inner_apply, RCLike.re_to_real, star_trivial,
        conj_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hdecomp]
    positivity

/-- Compactness of every RKHS covariance operator for `repairedRationalSymmKernel ρ` (`|ρ| ≤ 1`).
-/
theorem isCompactOperator_rkhsCovarianceOp_repairedRationalSymmKernel {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (s : ℝ) :
    IsCompactOperator (rkhsCovarianceOp (posSemidef_repairedRationalSymmKernel hρ) s) :=
  (isCompactOperator_rkhsCovarianceOp_iff (posSemidef_repairedRationalSymmKernel hρ) s).mpr
    (isCompactOperator_of_locallyCompactSpace_dom (repairedRationalSymmKernel ρ s s))

/-- Explicit coordinate action and sequential convergence for `repairedRationalSymmKernel ρ`. -/
theorem rkhsCovarianceOp_repairedRationalSymmKernel_inducedSection_and_tendsto {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (s t : ℝ) :
    (∀ a : EuclideanSpace ℝ (Fin 2),
      rkhsCovarianceOp (posSemidef_repairedRationalSymmKernel hρ) s
          (inducedSection (posSemidef_repairedRationalSymmKernel hρ) t a) =
        inducedSection (posSemidef_repairedRationalSymmKernel hρ) s
          (WithLp.toLp 2
            ![a 0 / (1 + |s - t|) + ρ * a 1 / (1 + |s - t|),
              ρ * a 0 / (1 + |s - t|) + a 1 / (1 + |s - t|)])) ∧
      ∀ (a : ℕ → EuclideanSpace ℝ (Fin 2)) (a₀ : EuclideanSpace ℝ (Fin 2)),
        Tendsto a atTop (𝓝 a₀) →
          Tendsto (fun n ↦ rkhsCovarianceOp (posSemidef_repairedRationalSymmKernel hρ) s
            (inducedSection (posSemidef_repairedRationalSymmKernel hρ) t (a n))) atTop
            (𝓝 (rkhsCovarianceOp (posSemidef_repairedRationalSymmKernel hρ) s
              (inducedSection (posSemidef_repairedRationalSymmKernel hρ) t a₀))) :=
  ⟨fun a ↦ by rw [rkhsCovarianceOp_inducedSection, repairedRationalSymmKernel_def],
    fun _ _ ha ↦ tendsto_rkhsCovarianceOp_inducedSection
      (posSemidef_repairedRationalSymmKernel hρ) s t ha⟩

end RationalSymmExample

/-! ### 6. Joint Infinite-Dimensional Non-Vacuity Witnesses on `ℓ²(ℕ, ℂ)` -/

section InfiniteDimensionalWitnesses

/-- Square-summable complex sequence space `ℓ²(ℕ, ℂ) = lp (fun _ : ℕ ↦ ℂ) 2`. -/
abbrev L2NatC : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The complex sequence space `lp (fun _ : ℕ ↦ ℂ) 2` is infinite-dimensional. -/
theorem not_finiteDimensional_l2_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : L2NatC)) := by
    refine Orthonormal.linearIndependent (𝕜 := ℂ) ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · simp
    · change ⟪(lp.single 2 i (1 : ℂ) : L2NatC), lp.single 2 j (1 : ℂ)⟫_ℂ = 0
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]
  have hcard := hli.cardinal_le_rank
  rw [Cardinal.mk_nat, ← Module.finrank_eq_rank ℂ L2NatC] at hcard
  exact not_lt_of_ge hcard (Cardinal.natCast_lt_aleph0)

private theorem inv_nat_succ_le_one (n : ℕ) : ((n + 1 : ℝ)⁻¹ : ℝ) ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith)

private theorem norm_inv_nat_succ_mul_le (n : ℕ) (z : ℂ) :
    ‖(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
  have hpos : 0 < (n + 1 : ℝ) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  exact mul_le_of_le_one_left (norm_nonneg z) (inv_nat_succ_le_one n)

private noncomputable def harmonicDiagLinearMap : L2NatC →ₗ[ℂ] L2NatC where
  toFun x :=
    ⟨fun n ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * x n,
      (lp.memℓp x).norm.mono fun n ↦ norm_inv_nat_succ_mul_le n (x n)⟩
  map_add' x y := by
    ext n
    change (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (x n + y n) =
      (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * x n + (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * y n
    ring
  map_smul' c x := by
    ext n
    change (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (c * x n) =
      c * ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * x n)
    ring

/-- Positive compact infinite-rank diagonal operator `D : (x_n) ↦ ((n + 1)⁻¹ x_n)` on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def harmonicDiagOp : L2NatC →L[ℂ] L2NatC :=
  harmonicDiagLinearMap.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) fun n ↦ ?_
    exact norm_inv_nat_succ_mul_le n (x n)

/-- Coordinate evaluation of `harmonicDiagOp`. -/
@[simp, grind =]
theorem harmonicDiagOp_apply (x : L2NatC) (n : ℕ) :
    harmonicDiagOp x n = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * x n := by
  rfl

private noncomputable def harmonicDiagTruncLinearMap (N : ℕ) : L2NatC →ₗ[ℂ] L2NatC where
  toFun x := ∑ k ∈ Finset.range N,
    ((((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) * x k) • (lp.single 2 k (1 : ℂ) : L2NatC)
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring

private theorem harmonicDiagTruncLinearMap_apply (N : ℕ) (x : L2NatC) (n : ℕ) :
    harmonicDiagTruncLinearMap N x n =
      if n < N then (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * x n else 0 := by
  change (⇑(∑ k ∈ Finset.range N,
    ((((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) * x k) • (lp.single 2 k (1 : ℂ) : L2NatC))) n = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n < N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      have hnk : n ≠ k := hkn.symm
      simp [lp.coeFn_single, Pi.single_eq_of_ne hnk]
    · intro hn'
      exact absurd (Finset.mem_range.mpr hn) hn'
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnk : n ≠ k := fun h ↦ hn (h ▸ Finset.mem_range.mp hk)
    simp [lp.coeFn_single, Pi.single_eq_of_ne hnk]

private noncomputable def harmonicDiagTruncOp (N : ℕ) : L2NatC →L[ℂ] L2NatC :=
  (harmonicDiagTruncLinearMap N).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    refine lp.norm_mono (p := 2) (by norm_num) fun n ↦ ?_
    change ‖harmonicDiagTruncLinearMap N x n‖ ≤ ‖x n‖
    rw [harmonicDiagTruncLinearMap_apply]
    split_ifs
    · exact norm_inv_nat_succ_mul_le n (x n)
    · rw [norm_zero]
      exact norm_nonneg (x n)

private theorem norm_harmonicDiagOp_sub_trunc_le (N : ℕ) :
    ‖harmonicDiagOp - harmonicDiagTruncOp N‖ ≤ ((N + 1 : ℝ)⁻¹ : ℝ) := by
  have hNpos : 0 < (N + 1 : ℝ) := by positivity
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine opNorm_le_bound _ (inv_nonneg.mpr hNpos.le) fun x ↦ ?_
  refine lp.norm_le_of_forall_sum_le hp (mul_nonneg (inv_nonneg.mpr hNpos.le) (norm_nonneg x))
    fun s ↦ ?_
  have hterm (n : ℕ) :
      ‖(harmonicDiagOp - harmonicDiagTruncOp N) x n‖ ^ (2 : ℝ≥0∞).toReal ≤
        ((N + 1 : ℝ)⁻¹ ^ (2 : ℝ≥0∞).toReal) * ‖x n‖ ^ (2 : ℝ≥0∞).toReal := by
    have hcoord : ‖(harmonicDiagOp - harmonicDiagTruncOp N) x n‖ ≤ (N + 1 : ℝ)⁻¹ * ‖x n‖ := by
      change ‖harmonicDiagOp x n - harmonicDiagTruncLinearMap N x n‖ ≤ _
      rw [harmonicDiagOp_apply, harmonicDiagTruncLinearMap_apply]
      split_ifs with hn
      · rw [sub_self, norm_zero]
        positivity
      · rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by positivity))]
        have hle : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by
          have : N ≤ n := Nat.le_of_not_lt hn
          exact_mod_cast Nat.add_le_add_right this 1
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hNpos hle) (norm_nonneg _)
    calc ‖(harmonicDiagOp - harmonicDiagTruncOp N) x n‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ((N + 1 : ℝ)⁻¹ * ‖x n‖) ^ (2 : ℝ≥0∞).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hcoord hp.le
      _ = ((N + 1 : ℝ)⁻¹ ^ (2 : ℝ≥0∞).toReal) * ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
          Real.mul_rpow (inv_nonneg.mpr hNpos.le) (norm_nonneg _)
  calc ∑ n ∈ s, ‖(harmonicDiagOp - harmonicDiagTruncOp N) x n‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ n ∈ s, ((N + 1 : ℝ)⁻¹ ^ (2 : ℝ≥0∞).toReal) * ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = ((N + 1 : ℝ)⁻¹ ^ (2 : ℝ≥0∞).toReal) * ∑ n ∈ s, ‖x n‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [← Finset.mul_sum]
    _ ≤ ((N + 1 : ℝ)⁻¹ ^ (2 : ℝ≥0∞).toReal) * ‖x‖ ^ (2 : ℝ≥0∞).toReal :=
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp x s) (by positivity)
    _ = ((N + 1 : ℝ)⁻¹ * ‖x‖) ^ (2 : ℝ≥0∞).toReal :=
        (Real.mul_rpow (inv_nonneg.mpr hNpos.le) (norm_nonneg _)).symm

/-- `harmonicDiagOp` is a compact operator on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isCompactOperator_harmonicDiagOp : IsCompactOperator harmonicDiagOp := by
  have htend : Tendsto harmonicDiagTruncOp atTop (𝓝 harmonicDiagOp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact norm_harmonicDiagOp_sub_trunc_le N
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine isCompactOperator_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  apply LinearMap.HasFiniteRange.isCompactOperator
  let S : Set L2NatC :=
    Set.range fun k : Fin N ↦ (lp.single 2 (k : ℕ) (1 : ℂ) : L2NatC)
  have hfinS : FiniteDimensional ℂ (Submodule.span ℂ S) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hle : LinearMap.range (harmonicDiagTruncOp N : L2NatC →ₗ[ℂ] L2NatC) ≤
      Submodule.span ℂ S := by
    rintro _ ⟨x, rfl⟩
    change harmonicDiagTruncLinearMap N x ∈ Submodule.span ℂ S
    dsimp [harmonicDiagTruncLinearMap]
    refine sum_mem fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
  have hfinRange :
      FiniteDimensional ℂ (LinearMap.range (harmonicDiagTruncOp N : L2NatC →ₗ[ℂ] L2NatC)) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Module.Finite.iff_fg.mp hfinRange

/-- `harmonicDiagOp` has infinite-dimensional range in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem not_finiteDimensional_range_harmonicDiagOp :
    ¬ FiniteDimensional ℂ (LinearMap.range (harmonicDiagOp : L2NatC →ₗ[ℂ] L2NatC)) := by
  intro hfin
  let v : ℕ → LinearMap.range (harmonicDiagOp : L2NatC →ₗ[ℂ] L2NatC) := fun n ↦
    ⟨lp.single 2 n (1 : ℂ),
      ⟨(((n : ℝ) + 1 : ℝ) : ℂ) • lp.single 2 n (1 : ℂ), by
        ext k
        change harmonicDiagOp ((((n : ℝ) + 1 : ℝ) : ℂ) • lp.single 2 n (1 : ℂ)) k =
          (lp.single 2 n (1 : ℂ) : L2NatC) k
        rw [harmonicDiagOp_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, smul_eq_mul]
        by_cases hkn : k = n
        · subst hkn
          have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
          rw [Pi.single_eq_same, mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ hne,
            Complex.ofReal_one]
        · rw [Pi.single_eq_of_ne hkn, mul_zero, mul_zero]⟩⟩
  have hli : LinearIndependent ℂ v := by
    refine LinearIndependent.of_comp (Submodule.subtype _) ?_
    refine Orthonormal.linearIndependent (𝕜 := ℂ) ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · simp [v]
    · change ⟪(lp.single 2 i (1 : ℂ) : L2NatC), lp.single 2 j (1 : ℂ)⟫_ℂ = 0
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]
  have hcard := hli.cardinal_le_rank
  rw [Cardinal.mk_nat,
    ← Module.finrank_eq_rank ℂ (LinearMap.range (harmonicDiagOp : L2NatC →ₗ[ℂ] L2NatC))] at hcard
  exact not_lt_of_ge hcard (Cardinal.natCast_lt_aleph0)

private theorem isPositive_harmonicDiagOp : harmonicDiagOp.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [coe_coe, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [harmonicDiagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · change 0 ≤ RCLike.re ⟪harmonicDiagOp x, x⟫_ℂ
    have hre : RCLike.re ⟪harmonicDiagOp x, x⟫_ℂ =
        ∑' n : ℕ, (n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 := by
      have hsum : Summable (fun n : ℕ ↦ ⟪harmonicDiagOp x n, x n⟫_ℂ) :=
        lp.summable_inner (harmonicDiagOp x) x
      rw [lp.inner_eq_tsum]
      change RCLike.reCLM (∑' n : ℕ, ⟪harmonicDiagOp x n, x n⟫_ℂ) = _
      rw [RCLike.reCLM.map_tsum hsum]
      refine tsum_congr fun n ↦ ?_
      have hterm : ⟪harmonicDiagOp x n, x n⟫_ℂ =
          ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (conj (x n) * x n) := by
        rw [harmonicDiagOp_apply, RCLike.inner_apply', RingHom.map_mul, Complex.conj_ofReal,
          mul_assoc]
      rw [RCLike.reCLM_apply, hterm, RCLike.re_to_complex, Complex.re_ofReal_mul,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre]
    exact tsum_nonneg fun n ↦ by positivity

/-- Infinite-dimensional Gaussian compact operator-valued kernel
`K(s, t) = exp(-(s - t)²) • harmonicDiagOp` on `X = ℝ` and `H = lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def infiniteDimCompactGaussianKernel (s t : ℝ) : L2NatC →L[ℂ] L2NatC :=
  (Real.exp (-(s - t) ^ 2) : ℂ) • harmonicDiagOp

/-- Explicit formula for `infiniteDimCompactGaussianKernel`. -/
theorem infiniteDimCompactGaussianKernel_def (s t : ℝ) :
    infiniteDimCompactGaussianKernel s t =
      (Real.exp (-(s - t) ^ 2) : ℂ) • harmonicDiagOp := by
  rfl

private theorem isOperatorPDKernel_scalar_smul_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℝ → ℝ → ℂ} (hk : Matrix.PosSemidef k)
    {T : H →L[ℂ] H} (hT : T.IsPositive) :
    IsOperatorPDKernel (fun s t : ℝ ↦ k s t • T) := by
  rw [isOperatorPDKernel_iff_posSemidef, posSemidef_iff_isHermitian_and_fin_sum]
  refine ⟨?_, fun n s a ↦ ?_⟩
  · refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hkh : conj (k y x) = k x y := by
      simpa only [RCLike.star_def] using hk.isHermitian.apply x y
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_eq_adjoint,
      map_smulₛₗ, hT.isSelfAdjoint.adjoint_eq, hkh]
  · let V : Submodule ℂ H := Submodule.span ℂ (Set.range a)
    have hVfin : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range a)
    have hVcomp : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    let TV : V →L[ℂ] V := V.orthogonalProjectionOnto ∘L T ∘L V.subtypeL
    have hTV_pos : TV.IsPositive := hT.orthogonalProjectionOnto_comp V
    obtain ⟨m, u, hTV_eq⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hTV_pos
    let w : Fin n → V := fun i ↦ ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hinner (i j : Fin n) :
        ⟪a i, (k (s i) (s j) • T) (a j)⟫_ℂ =
          ∑ r : Fin m, star ⟪u r, w i⟫_ℂ * k (s i) (s j) * ⟪u r, w j⟫_ℂ := by
      have hw : ⟪a i, T (a j)⟫_ℂ = ⟪w i, TV (w j)⟫_ℂ := by
        change ⟪(V.subtypeL (w i)), T (V.subtypeL (w j))⟫_ℂ =
          ⟪w i, V.orthogonalProjectionOnto (T (V.subtypeL (w j)))⟫_ℂ
        rw [← Submodule.adjoint_subtypeL, adjoint_inner_right]
      rw [smul_apply, inner_smul_right, hw, hTV_eq, sum_apply, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [rankOne_apply, inner_smul_right, RCLike.star_def, inner_conj_symm (w i) (u r)]
      ring
    simp_rw [Matrix.of_apply, hinner]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m,
            star ⟪u r, w i⟫_ℂ * k (s i) (s j) * ⟪u r, w j⟫_ℂ) =
          ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            star ⟪u r, w i⟫_ℂ * k (s i) (s j) * ⟪u r, w j⟫_ℂ := by
      calc (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m,
            star ⟪u r, w i⟫_ℂ * k (s i) (s j) * ⟪u r, w j⟫_ℂ)
          = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n,
              star ⟪u r, w i⟫_ℂ * k (s i) (s j) * ⟪u r, w j⟫_ℂ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
              star ⟪u r, w i⟫_ℂ * k (s i) (s j) * ⟪u r, w j⟫_ℂ := Finset.sum_comm
    rw [hswap, map_sum]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    have hr := (TauCeti.posSemidef_iff_finite_sum.mp hk).2 s (fun i ↦ ⟪u r, w i⟫_ℂ)
    exact (Complex.nonneg_iff.mp hr).1

private theorem posSemidef_gaussian_scalar :
    Matrix.PosSemidef (fun s t : ℝ ↦ (Real.exp (-(s - t) ^ 2) : ℂ)) := by
  have h := TauCeti.posSemidef_cexp_neg_sq_norm (V := ℝ)
  refine (show (fun s t : ℝ ↦ Complex.exp (-(‖s - t‖ ^ 2 : ℝ))) =
      fun s t : ℝ ↦ (Real.exp (-(s - t) ^ 2) : ℂ) from ?_) ▸ h
  ext s t
  rw [Complex.ofReal_exp, Real.norm_eq_abs, sq_abs, Complex.ofReal_neg, Complex.ofReal_pow]

/-- `infiniteDimCompactGaussianKernel` is an operator-valued positive definite kernel on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isOperatorPDKernel_infiniteDimCompactGaussianKernel :
    IsOperatorPDKernel infiniteDimCompactGaussianKernel :=
  isOperatorPDKernel_scalar_smul_pos posSemidef_gaussian_scalar isPositive_harmonicDiagOp

/-- Joint infinite-dimensional witness for the compactness and continuity theorems: on `X = ℝ` and
`H = lp (fun _ : ℕ ↦ ℂ) 2`, `infiniteDimCompactGaussianKernel` satisfies simultaneously
infinite-dimensionality of `H` and of the range of its diagonal operator, operator-valued positive
definiteness, joint norm continuity on `ℝ × ℝ`, compactness of all `K(s, t)`, and nonvanishing of
every RKHS covariance operator `V_s V_s^*`. -/
theorem infiniteDimCompactGaussianKernel_joint_witness :
    let hK := isOperatorPDKernel_iff_posSemidef.mp
      isOperatorPDKernel_infiniteDimCompactGaussianKernel
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ¬ FiniteDimensional ℂ (LinearMap.range (harmonicDiagOp : L2NatC →ₗ[ℂ] L2NatC)) ∧
      IsOperatorPDKernel infiniteDimCompactGaussianKernel ∧
      Continuous (Function.uncurry infiniteDimCompactGaussianKernel) ∧
      (∀ s t : ℝ, IsCompactOperator (infiniteDimCompactGaussianKernel s t)) ∧
      (∀ s : ℝ, IsCompactOperator (rkhsCovarianceOp hK s)) ∧
      (∀ s : ℝ, rkhsCovarianceOp hK s ≠ 0) := by
  intro hK
  refine ⟨not_finiteDimensional_l2_nat_complex, not_finiteDimensional_range_harmonicDiagOp,
    isOperatorPDKernel_infiniteDimCompactGaussianKernel, ?_, ?_, ?_, ?_⟩
  · have hsc : Continuous (fun p : ℝ × ℝ ↦ (Real.exp (-(p.1 - p.2) ^ 2) : ℂ)) := by fun_prop
    exact hsc.smul continuous_const
  · intro s t
    exact isCompactOperator_harmonicDiagOp.smul (Real.exp (-(s - t) ^ 2) : ℂ)
  · intro s
    exact (isCompactOperator_rkhsCovarianceOp_iff hK s).mpr
      (isCompactOperator_harmonicDiagOp.smul (Real.exp (-(s - s) ^ 2) : ℂ))
  · intro s hzero
    let e0 : L2NatC := lp.single 2 0 1
    have himg := DFunLike.congr_fun hzero (inducedSection hK s e0)
    rw [rkhsCovarianceOp_inducedSection, zero_apply] at himg
    have heval := congrArg (fun f : InducedRKHS hK ↦ f (s, e0)) himg
    have hval : (0 : InducedRKHS hK) (s, e0) = 0 := by
      rw [reproducing_inducedSection, inner_zero_right]
    rw [inducedSection_eval, hval] at heval
    simp only [Matrix.of_apply, infiniteDimCompactGaussianKernel_def, sub_self, zero_pow
      (by norm_num : 2 ≠ 0), neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul] at heval
    have hinner : ⟪e0, harmonicDiagOp (harmonicDiagOp e0)⟫_ℂ = 1 := by
      change ⟪lp.single 2 0 (1 : ℂ), harmonicDiagOp (harmonicDiagOp e0)⟫_ℂ = 1
      rw [lp.inner_single_left, harmonicDiagOp_apply, harmonicDiagOp_apply]
      have he00 : e0 0 = 1 := by simp [e0]
      rw [he00, RCLike.inner_apply, map_one]
      norm_num
    rw [hinner] at heval
    exact one_ne_zero heval

/-- Infinite-dimensional normalized Gaussian operator-valued kernel
`K(s, t) = exp(-(s - t)²) • 1` on `X = ℝ` and `H = lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def infiniteDimNormalizedGaussianKernel (s t : ℝ) : L2NatC →L[ℂ] L2NatC :=
  (Real.exp (-(s - t) ^ 2) : ℂ) • 1

/-- Explicit formula for `infiniteDimNormalizedGaussianKernel`. -/
theorem infiniteDimNormalizedGaussianKernel_def (s t : ℝ) :
    infiniteDimNormalizedGaussianKernel s t =
      (Real.exp (-(s - t) ^ 2) : ℂ) • 1 := by
  rfl

/-- Nontrivial unitary phase family `B s = exp(I * s) • 1` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def phaseUnitaryFamily (s : ℝ) : L2NatC →L[ℂ] L2NatC :=
  Complex.exp (Complex.I * s) • 1

/-- Explicit formula for `phaseUnitaryFamily`. -/
theorem phaseUnitaryFamily_def (s : ℝ) :
    phaseUnitaryFamily s = Complex.exp (Complex.I * s) • 1 := by
  rfl

/-- `infiniteDimNormalizedGaussianKernel` is an operator-valued positive definite kernel on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isOperatorPDKernel_infiniteDimNormalizedGaussianKernel :
    IsOperatorPDKernel infiniteDimNormalizedGaussianKernel :=
  isOperatorPDKernel_scalar_smul_pos posSemidef_gaussian_scalar ContinuousLinearMap.isPositive_one

/-- Joint infinite-dimensional witness for the normalized isometry/projection and unitary
extended-family theorems on `X = ℝ` and `H = lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem infiniteDimNormalizedGaussianKernel_joint_witness :
    let hK := isOperatorPDKernel_iff_posSemidef.mp
      isOperatorPDKernel_infiniteDimNormalizedGaussianKernel
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      IsOperatorPDKernel infiniteDimNormalizedGaussianKernel ∧
      Continuous (Function.uncurry infiniteDimNormalizedGaussianKernel) ∧
      (∀ s : ℝ, infiniteDimNormalizedGaussianKernel s s = 1) ∧
      (∀ s : ℝ, phaseUnitaryFamily s ∈ unitary (L2NatC →L[ℂ] L2NatC)) ∧
      phaseUnitaryFamily Real.pi ≠ 1 ∧
      (∀ s : ℝ, Isometry (transformedDilationOp hK phaseUnitaryFamily s) ∧
        IsSelfAdjoint (transformedRkhsCovOp hK phaseUnitaryFamily s) ∧
        IsIdempotentElem (transformedRkhsCovOp hK phaseUnitaryFamily s)) := by
  intro hK
  have hI : ∀ s : ℝ, infiniteDimNormalizedGaussianKernel s s = 1 := fun s ↦ by
    simp [infiniteDimNormalizedGaussianKernel_def]
  have hU : ∀ s : ℝ, phaseUnitaryFamily s ∈ unitary (L2NatC →L[ℂ] L2NatC) := fun s ↦ by
    rw [Unitary.mem_iff]
    have hconj : conj (Complex.exp (Complex.I * s)) = Complex.exp (-(Complex.I * s)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have hprod1 : conj (Complex.exp (Complex.I * s)) * Complex.exp (Complex.I * s) = 1 := by
      rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hprod2 : Complex.exp (Complex.I * s) * conj (Complex.exp (Complex.I * s)) = 1 := by
      rw [mul_comm, hprod1]
    have hadj : (phaseUnitaryFamily s).adjoint =
        conj (Complex.exp (Complex.I * s)) • (1 : L2NatC →L[ℂ] L2NatC) := by
      rw [phaseUnitaryFamily_def, map_smulₛₗ, adjoint_one]
    constructor
    · change (phaseUnitaryFamily s).adjoint ∘L phaseUnitaryFamily s = 1
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [comp_apply, hadj, phaseUnitaryFamily_def, smul_apply, one_apply_eq_self, smul_apply,
        one_apply_eq_self, smul_smul, hprod1, one_smul]
    · change phaseUnitaryFamily s ∘L (phaseUnitaryFamily s).adjoint = 1
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [comp_apply, hadj, phaseUnitaryFamily_def, smul_apply, one_apply_eq_self, smul_apply,
        one_apply_eq_self, smul_smul, hprod2, one_smul]
  refine ⟨not_finiteDimensional_l2_nat_complex,
    isOperatorPDKernel_infiniteDimNormalizedGaussianKernel, ?_, hI, hU, ?_, ?_⟩
  · have hsc : Continuous (fun p : ℝ × ℝ ↦ (Real.exp (-(p.1 - p.2) ^ 2) : ℂ)) := by fun_prop
    exact hsc.smul continuous_const
  · intro hpi
    have he0 := DFunLike.congr_fun hpi (lp.single 2 0 1)
    have hcoord := congrArg (fun x : L2NatC ↦ x 0) he0
    simp only [phaseUnitaryFamily_def, smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_single, Pi.single_eq_same, smul_eq_mul, mul_one, mul_comm Complex.I
        (Real.pi : ℂ), Complex.exp_pi_mul_I] at hcoord
    norm_num at hcoord
  · exact extended_family_unitary_of_isOperatorPDKernel
      isOperatorPDKernel_infiniteDimNormalizedGaussianKernel hI hU

end InfiniteDimensionalWitnesses

end Papers.arxiv_2511_00142

end
