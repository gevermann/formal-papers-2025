module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08181.Defs
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Cubic Regularized Subproblems, Coercivity, MFCQ, and KKT Conditions

This module formalizes the smooth epigraph and nonsmooth pointwise-maximum cubic regularized
subproblems, their equivalence, coercivity, Mangasarian–Fromovitz constraint qualification, and
exact and approximate Karush–Kuhn–Tucker optimality conditions from `arXiv:2506.08181v1` over
`EuclideanSpace ℝ (Fin n)`, proved under standard Lean axioms:

- **Component and pointwise-maximum cubic models**: `cubicModelComp` with exact Fréchet gradient
  formula everywhere (including at the base point `y = x`), and `cubicModel` as the pointwise
  supremum over `Fin m`.
- **Smooth epigraph nonlinear program and equivalence**: `cubicEpigraphNLP` on the Hilbert product
  `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`, global-minimizer equivalence
  `isMinOn_cubicEpigraphNLP_iff_isMinOn_cubicModel`, coercivity `tendsto_cubicModel_cobounded_atTop`
  for `σ > 0`, and global-minimizer existence `exists_isMinOn_cubicModel`.
- **MFCQ and exact/approximate KKT conditions**: unconditional Mangasarian–Fromovitz constraint
  qualification `hasMFCQ_cubicEpigraphNLP` along the vertical direction `d = (0, 1)`, exact KKT
  multiplier existence `exists_exactKKT_cubicSubproblem` and global KKT triple existence
  `exists_exactKKT_triple_cubicSubproblem`, unique recovery `eq_gamma_of_exactKKT` of the epigraph
  value `γ`, and unconditional existence `exists_isApproxKKTPair` of approximate KKT pairs
  `IsApproxKKTPair`.

## Main declarations

- `Papers.arxiv_2506_08181.cubicModelComp`, `Papers.arxiv_2506_08181.cubicModel`,
  `Papers.arxiv_2506_08181.cubicEpigraphNLP`
- `Papers.arxiv_2506_08181.isMinOn_cubicEpigraphNLP_iff_isMinOn_cubicModel`,
  `Papers.arxiv_2506_08181.tendsto_cubicModel_cobounded_atTop`,
  `Papers.arxiv_2506_08181.exists_isMinOn_cubicModel`
- `Papers.arxiv_2506_08181.hasMFCQ_cubicEpigraphNLP`,
  `Papers.arxiv_2506_08181.exists_exactKKT_cubicSubproblem`,
  `Papers.arxiv_2506_08181.exists_exactKKT_cubicSubproblem_of_isSelfAdjoint`,
  `Papers.arxiv_2506_08181.exists_exactKKT_triple_cubicSubproblem`,
  `Papers.arxiv_2506_08181.eq_gamma_of_exactKKT`
- `Papers.arxiv_2506_08181.IsApproxKKTPair`,
  `Papers.arxiv_2506_08181.exists_isApproxKKTPair`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`,
Sections 1 and 2, lines 269–283 and 340–357):
- Smooth epigraph cubic subproblem `\label{newtonproblem}` and nonsmooth model
  `\label{subprob:CubicNew-def:M-xsigma}`, `\label{def:M-xsigma-j}`:
  `cubicModelComp`, `cubicModel`, `cubicEpigraphNLP`,
  `isMinOn_cubicEpigraphNLP_iff_isMinOn_cubicModel`.
- Coercivity, global solution existence, MFCQ along `d = (0, 1)`, exact KKT `\label{eq:67}`, and
  uniqueness of `γ^+`:
  `tendsto_cubicModel_cobounded_atTop`, `exists_isMinOn_cubicModel`, `hasMFCQ_cubicEpigraphNLP`,
  `exists_exactKKT_cubicSubproblem`, `exists_exactKKT_cubicSubproblem_of_isSelfAdjoint`,
  `exists_exactKKT_triple_cubicSubproblem`, `eq_gamma_of_exactKKT`.
- Approximate KKT pair `\label{ineq:subprobInex1}`:
  `IsApproxKKTPair`, `exists_isApproxKKTPair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set Bornology
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient ContDiff
open scoped ENNReal

section CubicSubproblem

/-- Component cubic model
`M^j_{x,σ}(y) = ⟪g j, y - x⟫_ℝ + (1 / 2) * ⟪H j (y - x), y - x⟫_ℝ + (σ / 6) * ‖y - x‖ ^ 3`,
parametrized by gradient approximations `g`, Hessian approximations `H`, base point `x`, and
regularization parameter `σ`. -/
noncomputable def cubicModelComp {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ + (σ / 6 : ℝ) * ‖y - x‖ ^ 3

/-- Definitional unfolding of `cubicModelComp`. -/
theorem cubicModelComp_def {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    cubicModelComp g H x σ j y =
      ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ + (σ / 6 : ℝ) * ‖y - x‖ ^ 3 := by
  rfl

/-- Evaluation formula for `cubicModelComp`. -/
@[simp, grind =]
theorem cubicModelComp_apply {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    cubicModelComp g H x σ j y =
      ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ + (σ / 6 : ℝ) * ‖y - x‖ ^ 3 := by
  rfl

/-- Value of `cubicModelComp` at the base point `y = x` equals `0`. -/
theorem cubicModelComp_self {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) :
    cubicModelComp g H x σ j x = 0 := by
  simp

/-- Exact Fréchet gradient of `cubicModelComp` at every `y` (without assuming `H j` is
self-adjoint, symmetrizing `(1 / 2) • (H j + (H j).adjoint)`). -/
theorem hasGradientAt_cubicModelComp {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (cubicModelComp g H x σ j)
      (g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x)) +
        ((σ / 2 : ℝ) * ‖y - x‖) • (y - x)) y := by
  have hfn : cubicModelComp g H x σ j = fun z ↦
      ⟪g j, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (z - x), z - x⟫_ℝ + (σ / 6 : ℝ) * ‖z - x‖ ^ 3 :=
    funext (cubicModelComp_apply g H x σ j)
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun z ↦ ⟪g j, z - x⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g j)) y := by
    have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x)
        (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g j)).hasFDerivAt).comp y hs
  have hquad : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪H j (z - x), z - x⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x)))) y := by
    have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x)
        (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x
    have hHz : HasFDerivAt (fun z ↦ H j (z - x)) (H j) y :=
      (H j).hasFDerivAt.comp y hshift
    have hinner : HasFDerivAt (fun z ↦ ⟪H j (z - x), z - x⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (H j (y - x) + (H j).adjoint (y - x))) y := by
      refine (hHz.inner ℝ hshift).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, map_add]
      rw [add_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm (y - x) (H j v)]
    simpa [map_smul] using hinner.const_mul (1 / 2 : ℝ)
  have hcub : HasFDerivAt (fun z ↦ (σ / 6 : ℝ) * ‖z - x‖ ^ 3)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (((σ / 2 : ℝ) * ‖y - x‖) • (y - x))) y := by
    have hnorm3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖ ^ 3)
        (((3 : ℝ) * ‖y - x‖) • innerSL ℝ (y - x)) y := by
      have hp : (1 : ℝ) < (3 : ℝ) := by norm_num
      have hraw := (hasFDerivAt_norm_rpow (y - x) hp).comp y ((hasFDerivAt_id y).sub_const x)
      refine hraw.congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
      · exact Filter.Eventually.of_forall fun z ↦ (Real.rpow_natCast ‖z - x‖ 3).symm
      · rw [ContinuousLinearMap.comp_id]
        norm_num
    refine (hnorm3.const_mul (σ / 6 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  refine ((hlin.add hquad).add hcub).congr_fderiv ?_
  simp only [map_add]

/-- When `H j` is self-adjoint (symmetric), the gradient of `cubicModelComp` simplifies to
`g j + H j (y - x) + ((σ / 2) * ‖y - x‖) • (y - x)`. -/
theorem hasGradientAt_cubicModelComp_of_isSelfAdjoint {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {j : Fin m} (hH : IsSelfAdjoint (H j))
    (y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (cubicModelComp g H x σ j)
      (g j + H j (y - x) + ((σ / 2 : ℝ) * ‖y - x‖) • (y - x)) y := by
  have hgrad := hasGradientAt_cubicModelComp g H x σ j y
  have hadj : (H j).adjoint = H j := hH
  rw [hadj, ← two_smul ℝ (H j (y - x)), smul_smul] at hgrad
  simpa using hgrad

/-- Exact formula for `gradient (cubicModelComp g H x σ j) y` when `H j` is self-adjoint. -/
theorem gradient_cubicModelComp_of_isSelfAdjoint {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {j : Fin m} (hH : IsSelfAdjoint (H j))
    (y : EuclideanSpace ℝ (Fin n)) :
    gradient (cubicModelComp g H x σ j) y =
      g j + H j (y - x) + ((σ / 2 : ℝ) * ‖y - x‖) • (y - x) :=
  (hasGradientAt_cubicModelComp_of_isSelfAdjoint g H x σ hH y).gradient

/-- Continuity of `cubicModelComp g H x σ j`. -/
theorem continuous_cubicModelComp {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) :
    Continuous (cubicModelComp g H x σ j) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasGradientAt_cubicModelComp g H x σ j y).continuousAt

/-- Smooth (`ContDiff ℝ 1`) regularity of `cubicModelComp g H x σ j`. -/
theorem contDiff_one_cubicModelComp {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) :
    ContDiff ℝ 1 (cubicModelComp g H x σ j) := by
  have hfn : cubicModelComp g H x σ j = fun z ↦
      ⟪g j, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (z - x), z - x⟫_ℝ + (σ / 6 : ℝ) * ‖z - x‖ ^ 3 :=
    funext (cubicModelComp_apply g H x σ j)
  rw [hfn]
  have hlin : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪g j, z - x⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have hquad :
      ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ⟪H j (z - x), z - x⟫_ℝ) :=
    contDiff_const.mul (((H j).contDiff.comp (contDiff_id.sub contDiff_const)).inner ℝ
      (contDiff_id.sub contDiff_const))
  have hcub :
      ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (σ / 6 : ℝ) * ‖z - x‖ ^ 3) := by
    have hrpow : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (3 : ℝ)) :=
      contDiff_norm_rpow (by norm_num : (1 : ℝ) < 3)
    have hpow : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖ ^ 3) := by
      have hpow' : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖ ^ (3 : ℝ)) =
          fun z ↦ ‖z - x‖ ^ 3 := funext fun z ↦ Real.rpow_natCast ‖z - x‖ 3
      rw [← hpow']
      exact hrpow.comp (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul hpow
  exact (hlin.add hquad).add hcub

/-- Nonsmooth pointwise-maximum cubic model `M_{x,σ}(y) = max_{j} M^j_{x,σ}(y)`. -/
noncomputable def cubicModel {n m : ℕ} [NeZero m] (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ cubicModelComp g H x σ j y

/-- Definitional unfolding of `cubicModel`. -/
theorem cubicModel_def {n m : ℕ} [NeZero m] (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicModel g H x σ y =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ cubicModelComp g H x σ j y := by
  rfl

/-- Evaluation formula for `cubicModel`. -/
@[simp, grind =]
theorem cubicModel_apply {n m : ℕ} [NeZero m] (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicModel g H x σ y =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ cubicModelComp g H x σ j y := by
  rfl

/-- Value of `cubicModel` at the base point `y = x` equals `0`. -/
theorem cubicModel_self {n m : ℕ} [NeZero m] (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    cubicModel g H x σ x = 0 := by
  simp only [cubicModel_apply, cubicModelComp_self]
  exact Finset.sup'_const Finset.univ_nonempty (0 : ℝ)

/-- Every component model `cubicModelComp g H x σ j y` is bounded above by `cubicModel`. -/
theorem cubicModelComp_le_cubicModel {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    cubicModelComp g H x σ j y ≤ cubicModel g H x σ y := by
  rw [cubicModel_apply]
  exact Finset.le_sup' (fun k ↦ cubicModelComp g H x σ k y) (Finset.mem_univ j)

/-- Upper bound equivalence `cubicModel g H x σ y ≤ c ↔ ∀ j, cubicModelComp g H x σ j y ≤ c`. -/
theorem cubicModel_le_iff {n m : ℕ} [NeZero m] (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    cubicModel g H x σ y ≤ c ↔ ∀ j : Fin m, cubicModelComp g H x σ j y ≤ c := by
  simp only [cubicModel_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Continuity of `cubicModel`. -/
theorem continuous_cubicModel {n m : ℕ} [NeZero m] (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Continuous (cubicModel g H x σ) := by
  have hfn : cubicModel g H x σ = fun y ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ cubicModelComp g H x σ j y :=
    funext (cubicModel_apply g H x σ)
  rw [hfn]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
    continuous_cubicModelComp g H x σ j

/-- Smooth epigraph nonlinear program on the Hilbert product
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`, written in `Optimization.NonlinearProgram` form
`min { γ + (σ / 6) * ‖y - x‖ ^ 3 | γ - ⟪g j, y - x⟫_ℝ - (1 / 2) * ⟪H j (y - x), y - x⟫_ℝ ≥ 0 }`. -/
noncomputable def cubicEpigraphNLP {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Optimization.NonlinearProgram
      (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) (Fin 0) (Fin m) where
  obj p := p.snd + (σ / 6 : ℝ) * ‖p.fst - x‖ ^ 3
  eqCon i _ := Fin.elim0 i
  ineqCon j p := p.snd - (⟪g j, p.fst - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (p.fst - x), p.fst - x⟫_ℝ)

/-- Definitional unfolding of `cubicEpigraphNLP`. -/
theorem cubicEpigraphNLP_def {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    cubicEpigraphNLP g H x σ =
      { obj := fun p ↦ p.snd + (σ / 6 : ℝ) * ‖p.fst - x‖ ^ 3
        eqCon := fun i _ ↦ Fin.elim0 i
        ineqCon := fun j p ↦
          p.snd - (⟪g j, p.fst - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (p.fst - x), p.fst - x⟫_ℝ) } := by
  rfl

/-- Objective evaluation for `cubicEpigraphNLP`. -/
@[simp, grind =]
theorem cubicEpigraphNLP_obj {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    (cubicEpigraphNLP g H x σ).obj p = p.snd + (σ / 6 : ℝ) * ‖p.fst - x‖ ^ 3 := by
  rfl

/-- Inequality constraint evaluation for `cubicEpigraphNLP`. -/
@[simp, grind =]
theorem cubicEpigraphNLP_ineqCon {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    (cubicEpigraphNLP g H x σ).ineqCon j p =
      p.snd - (⟪g j, p.fst - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (p.fst - x), p.fst - x⟫_ℝ) := by
  rfl

/-- Feasibility equivalence for `cubicEpigraphNLP`: `(y, γ)` is feasible if and only if every
quadratic constraint `⟪g j, y - x⟫_ℝ + (1 / 2) * ⟪H j (y - x), y - x⟫_ℝ ≤ γ` holds. -/
theorem isFeasible_cubicEpigraphNLP_iff {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    (cubicEpigraphNLP g H x σ).IsFeasible p ↔
      ∀ j : Fin m, ⟪g j, p.fst - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (p.fst - x), p.fst - x⟫_ℝ ≤ p.snd := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, cubicEpigraphNLP_ineqCon, sub_nonneg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h⟩⟩

/-- Global-minimizer equivalence between the smooth epigraph cubic subproblem `cubicEpigraphNLP`
and the nonsmooth pointwise-maximum cubic subproblem `cubicModel`. -/
theorem isMinOn_cubicEpigraphNLP_iff_isMinOn_cubicModel {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    ((cubicEpigraphNLP g H x σ).IsFeasible (WithLp.toLp 2 (y, γ)) ∧
        IsMinOn (cubicEpigraphNLP g H x σ).obj (cubicEpigraphNLP g H x σ).feasibleSet
          (WithLp.toLp 2 (y, γ))) ↔
      IsMinOn (cubicModel g H x σ) Set.univ y ∧
        γ = Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
          ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ := by
  let qmax : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
      ⟪g j, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (z - x), z - x⟫_ℝ
  have hM_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      cubicModel g H x σ z = qmax z + (σ / 6 : ℝ) * ‖z - x‖ ^ 3 := fun z ↦ by
    rw [cubicModel_apply]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j _
      have hj : ⟪g j, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (z - x), z - x⟫_ℝ ≤ qmax z :=
        Finset.le_sup' (fun k : Fin m ↦
          ⟪g k, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H k (z - x), z - x⟫_ℝ) (Finset.mem_univ j)
      rw [cubicModelComp_apply]
      linarith
    · have hq : qmax z ≤ (Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
          cubicModelComp g H x σ j z) - (σ / 6 : ℝ) * ‖z - x‖ ^ 3 := by
        rw [Finset.sup'_le_iff]
        intro j _
        have hj := Finset.le_sup' (fun k : Fin m ↦ cubicModelComp g H x σ k z) (Finset.mem_univ j)
        rw [cubicModelComp_apply] at hj
        linarith
      linarith
  constructor
  · rintro ⟨hfeas, hmin⟩
    rw [isMinOn_iff] at hmin
    have hq_le : qmax y ≤ γ :=
      (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun j _ ↦
        (isFeasible_cubicEpigraphNLP_iff g H x σ _).mp hfeas j
    have hy_qmax_feas : (cubicEpigraphNLP g H x σ).IsFeasible (WithLp.toLp 2 (y, qmax y)) := by
      rw [isFeasible_cubicEpigraphNLP_iff]
      intro j
      exact Finset.le_sup' (fun k : Fin m ↦
        ⟪g k, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H k (y - x), y - x⟫_ℝ) (Finset.mem_univ j)
    have hγ_le : γ ≤ qmax y := by
      have hle := hmin _
        ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).mpr hy_qmax_feas)
      simp only [cubicEpigraphNLP_obj, WithLp.toLp_fst, WithLp.toLp_snd] at hle
      linarith
    have hγ_eq : γ = qmax y := le_antisymm hγ_le hq_le
    refine ⟨isMinOn_iff.mpr fun z _ ↦ ?_, hγ_eq⟩
    have hz_feas : (cubicEpigraphNLP g H x σ).IsFeasible (WithLp.toLp 2 (z, qmax z)) := by
      rw [isFeasible_cubicEpigraphNLP_iff]
      intro j
      exact Finset.le_sup' (fun k : Fin m ↦
        ⟪g k, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H k (z - x), z - x⟫_ℝ) (Finset.mem_univ j)
    have hle := hmin _ ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).mpr hz_feas)
    simp only [cubicEpigraphNLP_obj, WithLp.toLp_fst, WithLp.toLp_snd] at hle
    rw [hM_eq y, hM_eq z, ← hγ_eq]
    exact hle
  · rintro ⟨hmin, rfl⟩
    rw [isMinOn_iff] at hmin
    refine ⟨?_, isMinOn_iff.mpr fun p hp ↦ ?_⟩
    · rw [isFeasible_cubicEpigraphNLP_iff]
      intro j
      exact Finset.le_sup' (fun k : Fin m ↦
        ⟪g k, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H k (y - x), y - x⟫_ℝ) (Finset.mem_univ j)
    · have hfeas_p : ∀ j : Fin m,
          ⟪g j, p.fst - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (p.fst - x), p.fst - x⟫_ℝ ≤ p.snd :=
        (isFeasible_cubicEpigraphNLP_iff g H x σ p).mp
          ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).mp hp)
      have hq_le : qmax p.fst ≤ p.snd :=
        (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun j _ ↦ hfeas_p j
      have hy_le : cubicModel g H x σ y ≤ cubicModel g H x σ p.fst :=
        hmin p.fst (Set.mem_univ p.fst)
      rw [hM_eq y, hM_eq p.fst] at hy_le
      simp only [cubicEpigraphNLP_obj, WithLp.toLp_fst, WithLp.toLp_snd]
      linarith

/-- Coercivity of `cubicModel`: when `0 < σ`, `cubicModel g H x σ y → +∞` along the cobounded
filter (`‖y‖ → ∞`). -/
theorem tendsto_cubicModel_cobounded_atTop {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (cubicModel g H x σ) (cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
  let j0 : Fin m := ⟨0, NeZero.pos m⟩
  let a : ℝ := ‖g j0‖
  let b : ℝ := (1 / 2 : ℝ) * ‖H j0‖
  have hlower : ∀ y : EuclideanSpace ℝ (Fin n),
      (σ / 6 : ℝ) * ‖y - x‖ ^ 3 - b * ‖y - x‖ ^ 2 - a * ‖y - x‖ ≤ cubicModel g H x σ y := by
    intro y
    refine le_trans ?_ (cubicModelComp_le_cubicModel g H x σ j0 y)
    rw [cubicModelComp_apply]
    have hlin : -a * ‖y - x‖ ≤ ⟪g j0, y - x⟫_ℝ := by
      have hc : |⟪g j0, y - x⟫_ℝ| ≤ a * ‖y - x‖ := abs_real_inner_le_norm (g j0) (y - x)
      linarith [(abs_le.mp hc).1]
    have hquad : -b * ‖y - x‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪H j0 (y - x), y - x⟫_ℝ := by
      have hc : |⟪H j0 (y - x), y - x⟫_ℝ| ≤ ‖H j0 (y - x)‖ * ‖y - x‖ :=
        abs_real_inner_le_norm _ _
      have hop : ‖H j0 (y - x)‖ ≤ ‖H j0‖ * ‖y - x‖ := (H j0).le_opNorm (y - x)
      have hmul : ‖H j0 (y - x)‖ * ‖y - x‖ ≤ ‖H j0‖ * ‖y - x‖ ^ 2 := by
        calc
          ‖H j0 (y - x)‖ * ‖y - x‖ ≤ (‖H j0‖ * ‖y - x‖) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hop (norm_nonneg _)
          _ = ‖H j0‖ * ‖y - x‖ ^ 2 := by ring
      have hc' : -(‖H j0‖ * ‖y - x‖ ^ 2) ≤ ⟪H j0 (y - x), y - x⟫_ℝ := by
        linarith [(abs_le.mp (hc.trans hmul)).1]
      dsimp only [b]
      linarith
    linarith
  have hnorm_sub : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖)
      (cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
    simpa only [dist_eq_norm] using Metric.tendsto_dist_right_cobounded_atTop x
  have hpoly : Tendsto (fun r : ℝ ↦ (σ / 6 : ℝ) * r ^ 3 - b * r ^ 2 - a * r) atTop atTop := by
    have hfactor : ∀ r : ℝ,
        (σ / 6 : ℝ) * r ^ 3 - b * r ^ 2 - a * r = r * ((σ / 6 : ℝ) * r ^ 2 - b * r - a) :=
      fun r ↦ by ring
    simp_rw [hfactor]
    have hquad_tend : Tendsto (fun r : ℝ ↦ (σ / 6 : ℝ) * r ^ 2 - b * r - a) atTop atTop := by
      have hq : ∀ r : ℝ, (σ / 6 : ℝ) * r ^ 2 - b * r - a =
          r * ((σ / 6 : ℝ) * r - b) - a := fun r ↦ by ring
      simp_rw [hq]
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      refine Tendsto.atTop_mul_atTop₀ tendsto_id ?_
      exact Tendsto.atTop_add (tendsto_id.const_mul_atTop (by positivity)) tendsto_const_nhds
    exact Tendsto.atTop_mul_atTop₀ tendsto_id hquad_tend
  exact tendsto_atTop_mono hlower (hpoly.comp hnorm_sub)

/-- Existence of a global minimizer for `cubicModel` whenever `0 < σ`. -/
theorem exists_isMinOn_cubicModel {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ y : EuclideanSpace ℝ (Fin n), IsMinOn (cubicModel g H x σ) Set.univ y := by
  have hlim : Tendsto (cubicModel g H x σ) (cocompact (EuclideanSpace ℝ (Fin n))) atTop := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_cubicModel_cobounded_atTop g H x hσ
  obtain ⟨y, hy⟩ := (continuous_cubicModel g H x σ).exists_forall_le hlim
  exact ⟨y, fun z _ ↦ hy z⟩

/-- Smoothness (`ContDiff ℝ 1`) of the objective and all constraints of `cubicEpigraphNLP`. -/
theorem contDiff_one_cubicEpigraphNLP {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    ContDiff ℝ 1 (cubicEpigraphNLP g H x σ).obj ∧
      (∀ i : Fin 0, ContDiff ℝ 1 ((cubicEpigraphNLP g H x σ).eqCon i)) ∧
      (∀ j : Fin m, ContDiff ℝ 1 ((cubicEpigraphNLP g H x σ).ineqCon j)) := by
  have hfst : ContDiff ℝ 1
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ p.fst) :=
    (WithLp.fstL (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
      (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).contDiff
  have hsnd : ContDiff ℝ 1
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ p.snd) :=
    (WithLp.sndL (p := (2 : ℝ≥0∞)) (𝕜 := ℝ)
      (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).contDiff
  refine ⟨?_, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
  · have hobj_fn : (cubicEpigraphNLP g H x σ).obj =
        fun p ↦ p.snd + (σ / 6 : ℝ) * ‖p.fst - x‖ ^ 3 :=
      funext (cubicEpigraphNLP_obj g H x σ)
    rw [hobj_fn]
    have hrpow : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (3 : ℝ)) :=
      contDiff_norm_rpow (by norm_num : (1 : ℝ) < 3)
    have hpow : ContDiff ℝ 1
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ ‖p.fst - x‖ ^ 3) := by
      have hpow' : (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ ‖p.fst - x‖ ^ (3 : ℝ)) =
          fun p ↦ ‖p.fst - x‖ ^ 3 := funext fun p ↦ Real.rpow_natCast ‖p.fst - x‖ 3
      rw [← hpow']
      exact hrpow.comp (hfst.sub contDiff_const)
    exact hsnd.add (contDiff_const.mul hpow)
  · have hcon_fn : (cubicEpigraphNLP g H x σ).ineqCon j =
        fun p ↦ p.snd - (⟪g j, p.fst - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (p.fst - x), p.fst - x⟫_ℝ) :=
      funext (cubicEpigraphNLP_ineqCon g H x σ j)
    rw [hcon_fn]
    have hlin : ContDiff ℝ 1
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ ⟪g j, p.fst - x⟫_ℝ) :=
      contDiff_const.inner ℝ (hfst.sub contDiff_const)
    have hquad : ContDiff ℝ 1
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦
          (1 / 2 : ℝ) * ⟪H j (p.fst - x), p.fst - x⟫_ℝ) :=
      contDiff_const.mul
        (((H j).contDiff.comp (hfst.sub contDiff_const)).inner ℝ (hfst.sub contDiff_const))
    exact hsnd.sub (hlin.add hquad)

/-- Exact Fréchet derivative of the objective of `cubicEpigraphNLP` at `p = (y, γ)`. -/
theorem hasFDerivAt_cubicEpigraphNLP_obj {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    HasFDerivAt (cubicEpigraphNLP g H x σ).obj
      (InnerProductSpace.toDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
        (WithLp.toLp 2 (((σ / 2 : ℝ) * ‖p.fst - x‖) • (p.fst - x), (1 : ℝ)))) p := by
  have hobj_fn : (cubicEpigraphNLP g H x σ).obj =
      fun q ↦ q.snd + (σ / 6 : ℝ) * ‖q.fst - x‖ ^ 3 :=
    funext (cubicEpigraphNLP_obj g H x σ)
  rw [hobj_fn]
  let fstL := WithLp.fstL (2 : ℝ≥0∞) ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let sndL := WithLp.sndL (2 : ℝ≥0∞) ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hsnd : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ q.snd) sndL p :=
    sndL.hasFDerivAt
  have hshift : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ q.fst - x)
      fstL p :=
    (fstL.hasFDerivAt (x := p)).sub_const x
  have hnorm3 : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ ‖q.fst - x‖ ^ 3)
      ((((3 : ℝ) * ‖p.fst - x‖) • innerSL ℝ (p.fst - x)).comp fstL) p := by
    have hp : (1 : ℝ) < (3 : ℝ) := by norm_num
    have hraw := (hasFDerivAt_norm_rpow (p.fst - x) hp).comp p hshift
    convert hraw using 1
    · ext q
      exact (Real.rpow_natCast ‖q.fst - x‖ 3).symm
    · norm_num
  have hobj : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        q.snd + (σ / 6 : ℝ) * ‖q.fst - x‖ ^ 3)
      (sndL + ((σ / 6 : ℝ) • (((3 : ℝ) * ‖p.fst - x‖) • innerSL ℝ (p.fst - x)).comp fstL)) p :=
    hsnd.add (hnorm3.const_mul (σ / 6 : ℝ))
  convert hobj using 1
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_smul_left,
    fstL, sndL, WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, smul_eq_mul,
    starRingEnd_apply, star_trivial, Real.inner_apply]
  change (σ / 2 * ‖p.fst - x‖) * ⟪p.fst - x, v.fst⟫_ℝ + 1 * v.snd =
    v.snd + σ / 6 * (3 * ‖p.fst - x‖ * ⟪p.fst - x, v.fst⟫_ℝ)
  ring

/-- Exact Fréchet derivative of the `j`-th inequality constraint of `cubicEpigraphNLP` at `p`. -/
theorem hasFDerivAt_cubicEpigraphNLP_ineqCon {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (j : Fin m)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    HasFDerivAt ((cubicEpigraphNLP g H x σ).ineqCon j)
      (InnerProductSpace.toDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
        (WithLp.toLp 2
          (-(g j + (1 / 2 : ℝ) • (H j (p.fst - x) + (H j).adjoint (p.fst - x))),
            (1 : ℝ)))) p := by
  have hcon_fn : (cubicEpigraphNLP g H x σ).ineqCon j =
      fun q ↦ q.snd - (⟪g j, q.fst - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (q.fst - x), q.fst - x⟫_ℝ) :=
    funext (cubicEpigraphNLP_ineqCon g H x σ j)
  rw [hcon_fn]
  let fstL := WithLp.fstL (2 : ℝ≥0∞) ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let sndL := WithLp.sndL (2 : ℝ≥0∞) ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hsnd : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ q.snd) sndL p :=
    sndL.hasFDerivAt
  have hshift : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ q.fst - x)
      fstL p :=
    (fstL.hasFDerivAt (x := p)).sub_const x
  have hlin : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ ⟪g j, q.fst - x⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g j)).comp fstL) p :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g j)).hasFDerivAt).comp p hshift
  have hHz : HasFDerivAt (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ H j (q.fst - x))
      ((H j).comp fstL) p :=
    (H j).hasFDerivAt.comp p hshift
  have hinner :
      HasFDerivAt
        (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ ⟪H j (q.fst - x), q.fst - x⟫_ℝ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (H j (p.fst - x) + (H j).adjoint (p.fst - x))).comp fstL) p := by
    refine (hHz.inner ℝ hshift).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, fstL, WithLp.fstL_apply, map_add]
    rw [add_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm (p.fst - x) (H j v.fst)]
  have hcon := hsnd.sub (hlin.add (hinner.const_mul (1 / 2 : ℝ)))
  refine hcon.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_neg_left, inner_add_left,
    inner_smul_left, fstL, sndL, WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul,
    starRingEnd_apply, star_trivial, Real.inner_apply]
  change v.snd - (⟪g j, v.fst⟫_ℝ + (1 / 2 : ℝ) * (⟪H j (p.fst - x), v.fst⟫_ℝ +
      ⟪(H j).adjoint (p.fst - x), v.fst⟫_ℝ)) =
    -(⟪g j, v.fst⟫_ℝ + (1 / 2 : ℝ) * (⟪H j (p.fst - x), v.fst⟫_ℝ +
      ⟪(H j).adjoint (p.fst - x), v.fst⟫_ℝ)) + 1 * v.snd
  ring

/-- Mangasarian–Fromovitz Constraint Qualification (`HasMFCQ`) holds unconditionally at every
point `(y, γ)` of `cubicEpigraphNLP`, witnessed by the vertical direction `d = (0, 1)`. -/
theorem hasMFCQ_cubicEpigraphNLP {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    (cubicEpigraphNLP g H x σ).HasMFCQ p := by
  refine ⟨linearIndependent_empty_type, WithLp.toLp 2 (0, (1 : ℝ)), fun i ↦ Fin.elim0 i, ?_⟩
  intro j _
  rw [(hasFDerivAt_cubicEpigraphNLP_ineqCon g H x σ j p).fderiv]
  simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_zero_right,
    Real.inner_apply, zero_add]
  norm_num

/-- Exact Karush–Kuhn–Tucker optimality conditions for `cubicEpigraphNLP` at any local (in
particular global) minimizer `(y, γ)`: there exist simplex weights `lam : Fin m → ℝ` (`0 ≤ lam j`,
`∑ j, lam j = 1`) satisfying complementary slackness and stationarity. -/
theorem exists_exactKKT_cubicSubproblem {n m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hfeas : ∀ j : Fin m, ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ ≤ γ)
    (hmin : IsLocalMinOn (cubicEpigraphNLP g H x σ).obj (cubicEpigraphNLP g H x σ).feasibleSet
      (WithLp.toLp 2 (y, γ))) :
    ∃ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j : Fin m, lam j = 1 ∧
      (∀ j, lam j * (⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ - γ) = 0) ∧
      ∑ j : Fin m, lam j •
        (g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x)) +
          ((σ / 2 : ℝ) * ‖y - x‖) • (y - x)) = 0 := by
  let P := cubicEpigraphNLP g H x σ
  let p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (y, γ)
  have hp_feas : P.IsFeasible p := (isFeasible_cubicEpigraphNLP_iff g H x σ p).mpr hfeas
  have hcont := contDiff_one_cubicEpigraphNLP g H x σ
  obtain ⟨μ, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ hp_feas hmin
    (hcont.1.differentiable one_ne_zero p) (fun i ↦ Fin.elim0 i)
    (fun j ↦ (hcont.2.2 j).contDiffAt) (hasMFCQ_cubicEpigraphNLP g H x σ p)
  have hstat := hkkt.stationarity
  rw [(hasFDerivAt_cubicEpigraphNLP_obj g H x σ p).fderiv] at hstat
  have hcon_fderiv : ∀ j : Fin m,
      fderiv ℝ (P.ineqCon j) p =
        InnerProductSpace.toDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
          (WithLp.toLp 2
            (-(g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x))), (1 : ℝ))) :=
    fun j ↦ (hasFDerivAt_cubicEpigraphNLP_ineqCon g H x σ j p).fderiv
  simp_rw [hcon_fderiv, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hstat
  have hsum_lam : ∑ j : Fin m, lam j = 1 := by
    have h0 := congr_arg (fun L : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) ↦
      L (WithLp.toLp 2 (0, (1 : ℝ)))) hstat
    simp only [sub_apply, sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      WithLp.prod_inner_apply, inner_zero_right, Real.inner_apply, mul_one, zero_add, smul_eq_mul,
      zero_apply] at h0
    linarith
  have hgrad_sum :
      ∑ j : Fin m, lam j •
        (g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x)) +
          ((σ / 2 : ℝ) * ‖y - x‖) • (y - x)) = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hv := congr_arg (fun L : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) ↦
      L (WithLp.toLp 2 (v, (0 : ℝ)))) hstat
    simp only [sub_apply, sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      WithLp.prod_inner_apply, Real.inner_apply, mul_zero, add_zero, smul_eq_mul,
      zero_apply] at hv
    simp only [sum_inner, inner_smul_left, inner_add_left, starRingEnd_apply, star_trivial,
      inner_zero_left]
    have hsep :
        ∑ j : Fin m,
          lam j * (⟪g j, v⟫_ℝ + (1 / 2 : ℝ) * (⟪H j (y - x), v⟫_ℝ +
            ⟪(H j).adjoint (y - x), v⟫_ℝ) + ((σ / 2 : ℝ) * ‖y - x‖) * ⟪y - x, v⟫_ℝ) =
        (∑ j : Fin m,
          lam j * ⟪g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x)), v⟫_ℝ) +
        (∑ j : Fin m, lam j) * (((σ / 2 : ℝ) * ‖y - x‖) * ⟪y - x, v⟫_ℝ) := by
      have hterm : ∀ j : Fin m,
          lam j * (⟪g j, v⟫_ℝ + (1 / 2 : ℝ) * (⟪H j (y - x), v⟫_ℝ +
            ⟪(H j).adjoint (y - x), v⟫_ℝ) + ((σ / 2 : ℝ) * ‖y - x‖) * ⟪y - x, v⟫_ℝ) =
          lam j * ⟪g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x)), v⟫_ℝ +
            lam j * (((σ / 2 : ℝ) * ‖y - x‖) * ⟪y - x, v⟫_ℝ) := fun j ↦ by
        simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsep, hsum_lam, one_mul]
    have hv' :
        ((σ / 2 : ℝ) * ‖y - x‖) * ⟪y - x, v⟫_ℝ -
          ∑ j : Fin m, lam j *
            ⟪-(g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x))), v⟫_ℝ = 0 := by
      simpa [p, inner_smul_left, smul_eq_mul] using hv
    simp_rw [inner_neg_left, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add] at hv'
    linarith
  refine ⟨lam, hkkt.2.1, hsum_lam, fun j ↦ ?_, hgrad_sum⟩
  have hcomp := hkkt.compl_slackness j
  simp only [P, p, cubicEpigraphNLP_ineqCon, WithLp.toLp_fst, WithLp.toLp_snd] at hcomp
  linarith

/-- Self-adjoint specialization of `exists_exactKKT_cubicSubproblem`: when every `H j` is
self-adjoint, the KKT stationarity sum simplifies to
`∑ j, lam j • (g j + H j (y - x) + ((σ / 2) * ‖y - x‖) • (y - x)) = 0`. -/
theorem exists_exactKKT_cubicSubproblem_of_isSelfAdjoint {n m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hH : ∀ j : Fin m, IsSelfAdjoint (H j))
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hfeas : ∀ j : Fin m, ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ ≤ γ)
    (hmin : IsLocalMinOn (cubicEpigraphNLP g H x σ).obj (cubicEpigraphNLP g H x σ).feasibleSet
      (WithLp.toLp 2 (y, γ))) :
    ∃ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j : Fin m, lam j = 1 ∧
      (∀ j, lam j * (⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ - γ) = 0) ∧
      ∑ j : Fin m, lam j • (g j + H j (y - x) + ((σ / 2 : ℝ) * ‖y - x‖) • (y - x)) = 0 := by
  obtain ⟨lam, hnn, hsum, hcomp, hstat⟩ :=
    exists_exactKKT_cubicSubproblem g H x σ y γ hfeas hmin
  refine ⟨lam, hnn, hsum, hcomp, ?_⟩
  refine Eq.trans ?_ hstat
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : (H j).adjoint = H j := hH j
  rw [hadj, ← two_smul ℝ (H j (y - x)), smul_smul]
  norm_num

/-- Combined global-solution and exact KKT triple existence for `cubicEpigraphNLP` whenever
`0 < σ` and every `H j` is self-adjoint: there exists `(y, γ, lam)` globally minimizing
`cubicEpigraphNLP` and satisfying all KKT conditions. -/
theorem exists_exactKKT_triple_cubicSubproblem {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hH : ∀ j : Fin m, IsSelfAdjoint (H j))
    (x : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (lam : Fin m → ℝ),
      (cubicEpigraphNLP g H x σ).IsFeasible (WithLp.toLp 2 (y, γ)) ∧
        IsMinOn (cubicEpigraphNLP g H x σ).obj (cubicEpigraphNLP g H x σ).feasibleSet
          (WithLp.toLp 2 (y, γ)) ∧
        (∀ j, 0 ≤ lam j) ∧ ∑ j : Fin m, lam j = 1 ∧
        (∀ j, lam j * (⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ - γ) = 0) ∧
        ∑ j : Fin m, lam j • (g j + H j (y - x) + ((σ / 2 : ℝ) * ‖y - x‖) • (y - x)) = 0 := by
  obtain ⟨y, hy_min⟩ := exists_isMinOn_cubicModel g H x hσ
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
    ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ
  have hnlp := (isMinOn_cubicEpigraphNLP_iff_isMinOn_cubicModel g H x σ y γ).mpr ⟨hy_min, rfl⟩
  have hfeas : ∀ j : Fin m, ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ ≤ γ :=
    fun j ↦ Finset.le_sup' (fun k : Fin m ↦
      ⟪g k, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H k (y - x), y - x⟫_ℝ) (Finset.mem_univ j)
  obtain ⟨lam, hnn, hsum, hcomp, hstat⟩ :=
    exists_exactKKT_cubicSubproblem_of_isSelfAdjoint g H hH x σ y γ hfeas hnlp.2.isLocalMinOn
  exact ⟨y, γ, lam, hnlp.1, hnlp.2, hnn, hsum, hcomp, hstat⟩

/-- Unique recovery of the epigraph scalar `γ` at any primal-dual KKT point: if `∑ j, lam j = 1`
with `0 ≤ lam j`, primal feasibility holds, and complementary slackness `lam j * (q_j(y) - γ) = 0`
holds, then `γ = max_j q_j(y)`. -/
theorem eq_gamma_of_exactKKT {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (lam : Fin m → ℝ)
    (hfeas : ∀ j : Fin m, ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ ≤ γ)
    (hnn : ∀ j : Fin m, 0 ≤ lam j) (hsum : ∑ j : Fin m, lam j = 1)
    (hcomp : ∀ j : Fin m,
      lam j * (⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ - γ) = 0) :
    γ = Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
      ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ := by
  have hle : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
      ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ) ≤ γ :=
    (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun j _ ↦ hfeas j
  have hpos_ex : ∃ j : Fin m, 0 < lam j := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ j : Fin m, lam j = 0 := fun j ↦ le_antisymm (hnone j) (hnn j)
    have hsum0 : ∑ j : Fin m, lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    linarith
  obtain ⟨j0, hj0⟩ := hpos_ex
  have hcomp0 := (mul_eq_zero.mp (hcomp j0)).resolve_left hj0.ne'
  have hge : γ ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
      ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ := by
    have hj0_le : ⟪g j0, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j0 (y - x), y - x⟫_ℝ ≤
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
          ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ :=
      Finset.le_sup' (fun j : Fin m ↦
        ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ) (Finset.mem_univ j0)
    linarith
  exact le_antisymm hge hle

/-- Approximate KKT pair `(y, lam)` for the cubic subproblem at `(x, σ)` with tolerance `θ`:
`M_{x,σ}(y) ≤ 0`, probability simplex multiplier `0 ≤ lam j` and `∑ j, lam j = 1`, and
`‖∑ j, lam j • gradient (cubicModelComp g H x σ j) y‖ ≤ θ * ‖y - x‖ ^ 2`. -/
def IsApproxKKTPair {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ θ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) : Prop :=
  cubicModel g H x σ y ≤ 0 ∧
    (∀ j : Fin m, 0 ≤ lam j) ∧
    ∑ j : Fin m, lam j = 1 ∧
    ‖∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) y‖ ≤ θ * ‖y - x‖ ^ 2

/-- Definitional unfolding of `IsApproxKKTPair`. -/
theorem isApproxKKTPair_def {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (σ θ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    IsApproxKKTPair g H x σ θ y lam =
      (cubicModel g H x σ y ≤ 0 ∧
        (∀ j : Fin m, 0 ≤ lam j) ∧
        ∑ j : Fin m, lam j = 1 ∧
        ‖∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) y‖ ≤ θ * ‖y - x‖ ^ 2) := by
  rfl

/-- Logical characterization of `IsApproxKKTPair`. -/
@[simp, grind =]
theorem isApproxKKTPair_iff {n m : ℕ} [NeZero m]
    {g : Fin m → EuclideanSpace ℝ (Fin n)}
    {H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {σ θ : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} :
    IsApproxKKTPair g H x σ θ y lam ↔
      cubicModel g H x σ y ≤ 0 ∧
        (∀ j : Fin m, 0 ≤ lam j) ∧
        ∑ j : Fin m, lam j = 1 ∧
        ‖∑ j : Fin m, lam j • gradient (cubicModelComp g H x σ j) y‖ ≤ θ * ‖y - x‖ ^ 2 := by
  rfl

/-- Unconditional existence of an approximate KKT pair whenever `0 < σ` and `0 ≤ θ`, obtained from
any global minimizer of `cubicModel` via its exact KKT multiplier of `cubicEpigraphNLP`. -/
theorem exists_isApproxKKTPair {n m : ℕ} [NeZero m]
    (g : Fin m → EuclideanSpace ℝ (Fin n))
    (H : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ) :
    ∃ (y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ),
      IsApproxKKTPair g H x σ θ y lam := by
  obtain ⟨y, hy_min⟩ := exists_isMinOn_cubicModel g H x hσ
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
    ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ
  have hnlp_min :=
    (isMinOn_cubicEpigraphNLP_iff_isMinOn_cubicModel g H x σ y γ).mpr ⟨hy_min, rfl⟩
  have hfeas : ∀ j : Fin m, ⟪g j, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H j (y - x), y - x⟫_ℝ ≤ γ :=
    fun j ↦ Finset.le_sup' (fun k : Fin m ↦
      ⟪g k, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H k (y - x), y - x⟫_ℝ) (Finset.mem_univ j)
  obtain ⟨lam, hnn, hsum, _, hstat⟩ :=
    exists_exactKKT_cubicSubproblem g H x σ y γ hfeas hnlp_min.2.isLocalMinOn
  have hgrad_eq : ∀ j : Fin m, gradient (cubicModelComp g H x σ j) y =
      g j + (1 / 2 : ℝ) • (H j (y - x) + (H j).adjoint (y - x)) +
        ((σ / 2 : ℝ) * ‖y - x‖) • (y - x) :=
    fun j ↦ (hasGradientAt_cubicModelComp g H x σ j y).gradient
  refine ⟨y, lam, isApproxKKTPair_iff.mpr ⟨?_, hnn, hsum, ?_⟩⟩
  · have hy_le_x : cubicModel g H x σ y ≤ cubicModel g H x σ x := hy_min (Set.mem_univ x)
    simpa only [cubicModel_self] using hy_le_x
  · simp_rw [hgrad_eq, hstat, norm_zero]
    exact mul_nonneg hθ (sq_nonneg _)

end CubicSubproblem

end Papers.arxiv_2506_08181
