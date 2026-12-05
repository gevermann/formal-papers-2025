module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou and Nicolas Loizou,
   "Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
   Without Small (Sub)Gradients", arXiv:2512.02342v3 (2026-06-02 revision),
   https://arxiv.org/abs/2512.02342. Original paper copyright (c) 2025-2026 Dimitris Oikonomou
   and Nicolas Loizou, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.SupportVectorMachine.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2512_02342.AdaptiveSafeguardConvergence
public import Papers.arxiv_2512_02342.MomentumConvergence
public import Papers.arxiv_2512_02342.SubgradientConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Synthetic SVM and Phase-Retrieval Benchmarks, Non-Vacuity Instantiations, and Calculus Analysis

This module formalizes the synthetic benchmark losses and subgradient formulas from Section 4.1 of
Dimitris Oikonomou and Nicolas Loizou, *"Safeguarded Stochastic Polyak Step Sizes for Non-smooth
Optimization: Robust Performance Without Small (Sub)Gradients"*, `arXiv:2512.02342v3` (2026-06-02
revision), and instantiates the main convergence theorems end-to-end on concrete non-smooth problems
over `(ℕ → Fin 2, Papers.arxiv_2512_02342.uniformSampleMeasure 2)`:

1. **Support Vector Machine (SVM) hinge loss and subgradient oracle**: `svmHingeLoss` (built on
   canonical `Optimization.hingeLoss` from `PaperLib.Optimization.SupportVectorMachine.Basic`)
   and `svmHingeSubgrad` on arbitrary real inner product spaces, establishing nonnegativity, global
   convexity, `(|b| * ‖a‖)`-Lipschitz continuity, global membership in `hilbertSubdiff` (including
   on the active kink hyperplane `b * ⟪a, x⟫_ℝ = 1`), and genuine Fréchet non-differentiability
   along the kink hyperplane (`not_differentiableAt_svmHingeLoss_of_mul_inner_eq_one`,
   `not_differentiableAt_svmHingeLoss_kink`).
2. **Concrete non-interpolated 2D SVM benchmark (`0 < spsVariance`) & standing-hypothesis
   non-vacuity**: opposing hinge components `svmNonInterpLoss` and `svmNonInterpSubgrad` on
   `EuclideanSpace ℝ (Fin 2)` with global minimizer `0`, optimal empirical risk `1`, positive
   variance `spsVariance = 1`, genuine componentwise non-smoothness, joint standing-hypothesis
   non-vacuity witness `exists_joint_witness_safeguarded_polyak`, and end-to-end stochastic
   convergence instantiations for `spsSafeIter`, `clippedSpsIter`, `imaIterX` with constant momentum
   `λ_t = 9` (`β = 0.9`), `imaIterX` with linear last-iterate momentum `λ_t = t`, and `emaFloorIter`
   (Corollary E.2).
3. **Concrete interpolated 2D SVM benchmark (`spsVariance = 0`)**: orthogonal hinge components
   `svmInterpLoss` and `svmInterpSubgrad` on `EuclideanSpace ℝ (Fin 2)` sharing the joint kink
   minimizer `svmInterpMin = e_0 + e_1` where `svmInterpLoss i svmInterpMin = 0`,
   `spsVariance = 0`, both kinks are active (`¬ DifferentiableAt`), and both `spsSafeIter` and
   uncapped `loizouSpsIter` converge at exact `O(1 / √T)` Cesàro rate.
4. **Phase-retrieval loss, smooth-locus gradient, and kink analysis**: `phaseRetrievalLoss`,
   non-convexity on `EuclideanSpace ℝ (Fin 2)` (`not_convexOn_phaseRetrievalLoss_fin2`), the
   exact Hilbert gradient `phaseRetrievalGrad` on the smooth locus `⟪a, x⟫_ℝ ^ 2 ≠ b`
   (`hasGradientAt_phaseRetrievalLoss_of_sq_ne`), subgradient membership on the kink locus
   `⟪a, x⟫_ℝ ^ 2 = b` (`phaseRetrievalGrad_mem_hilbertSubdiff_of_sq_eq`), and genuine Fréchet
   non-differentiability at active positive-measurement kinks (`0 < b`,
   `not_differentiableAt_phaseRetrievalLoss_of_sq_eq`).

## Main declarations

- **SVM hinge loss & subgradient**: `Papers.arxiv_2512_02342.svmHingeLoss`,
  `Papers.arxiv_2512_02342.svmHingeLoss_eq_hingeLoss`,
  `Papers.arxiv_2512_02342.svmHingeSubgrad`,
  `Papers.arxiv_2512_02342.svmHingeLoss_nonneg`,
  `Papers.arxiv_2512_02342.convexOn_svmHingeLoss`,
  `Papers.arxiv_2512_02342.abs_svmHingeLoss_sub_le`,
  `Papers.arxiv_2512_02342.svmHingeSubgrad_mem_hilbertSubdiff`,
  `Papers.arxiv_2512_02342.not_differentiableAt_svmHingeLoss_of_mul_inner_eq_one`,
  `Papers.arxiv_2512_02342.not_differentiableAt_svmHingeLoss_kink`.
- **Non-interpolated 2D SVM benchmark & end-to-end convergence**:
  `Papers.arxiv_2512_02342.svmNonInterpLoss`, `Papers.arxiv_2512_02342.svmNonInterpSubgrad`,
  `Papers.arxiv_2512_02342.empiricalRisk_svmNonInterpLoss_zero`,
  `Papers.arxiv_2512_02342.isMinOn_empiricalRisk_svmNonInterpLoss_zero`,
  `Papers.arxiv_2512_02342.spsVariance_svmNonInterpLoss_eq_one`,
  `Papers.arxiv_2512_02342.spsVariance_svmNonInterpLoss_pos`,
  `Papers.arxiv_2512_02342.not_differentiable_svmNonInterpLoss`,
  `Papers.arxiv_2512_02342.exists_joint_witness_safeguarded_polyak`,
  `Papers.arxiv_2512_02342.svmNonInterp_spsSafe_cesaro_le`,
  `Papers.arxiv_2512_02342.svmNonInterp_clippedSps_cesaro_le`,
  `Papers.arxiv_2512_02342.svmNonInterp_ima_cesaro_le`,
  `Papers.arxiv_2512_02342.svmNonInterp_ima_last_le`,
  `Papers.arxiv_2512_02342.svmNonInterp_emaFloor_cesaro_le`.
- **Interpolated 2D SVM benchmark & end-to-end convergence**:
  `Papers.arxiv_2512_02342.svmInterpLoss`, `Papers.arxiv_2512_02342.svmInterpSubgrad`,
  `Papers.arxiv_2512_02342.svmInterpMin`,
  `Papers.arxiv_2512_02342.svmInterpLoss_svmInterpMin`,
  `Papers.arxiv_2512_02342.isMinOn_empiricalRisk_svmInterpLoss_svmInterpMin`,
  `Papers.arxiv_2512_02342.not_differentiableAt_svmInterpLoss_svmInterpMin`,
  `Papers.arxiv_2512_02342.spsVariance_svmInterpLoss_eq_zero`,
  `Papers.arxiv_2512_02342.svmInterp_spsSafe_cesaro_le`,
  `Papers.arxiv_2512_02342.svmInterp_loizouSps_cesaro_le`.
- **Phase retrieval & calculus analysis**: `Papers.arxiv_2512_02342.phaseRetrievalLoss`,
  `Papers.arxiv_2512_02342.phaseRetrievalLoss_nonneg`,
  `Papers.arxiv_2512_02342.phaseRetrievalGrad`,
  `Papers.arxiv_2512_02342.not_convexOn_phaseRetrievalLoss_fin2`,
  `Papers.arxiv_2512_02342.hasGradientAt_phaseRetrievalLoss_of_sq_ne`,
  `Papers.arxiv_2512_02342.phaseRetrievalGrad_mem_hilbertSubdiff_of_sq_eq`,
  `Papers.arxiv_2512_02342.not_differentiableAt_phaseRetrievalLoss_of_sq_eq`.

## Source correspondence

`main.tex` (`arXiv:2512.02342v3`, 2026-06-02 revision):
- Section 4.1 (`\label{sec:numpy}`, lines 431–444): `svmHingeLoss`, `svmHingeLoss_eq_hingeLoss`,
  `svmHingeSubgrad`, `svmHingeLoss_nonneg`, `convexOn_svmHingeLoss`, `abs_svmHingeLoss_sub_le`,
  `svmHingeSubgrad_mem_hilbertSubdiff`, `not_differentiableAt_svmHingeLoss_kink`,
  `phaseRetrievalLoss`, `phaseRetrievalGrad`, `not_convexOn_phaseRetrievalLoss_fin2`,
  `hasGradientAt_phaseRetrievalLoss_of_sq_ne`, `phaseRetrievalGrad_mem_hilbertSubdiff_of_sq_eq`,
  `not_differentiableAt_phaseRetrievalLoss_of_sq_eq`.
- Section 4.1 (`\label{sec:numpy}`, lines 446–452) together with `\label{thm:sgd-M-lip}`, and
  `\label{cor:ema-floor}`: `svmNonInterpLoss`,
  `svmNonInterpSubgrad`, `exists_joint_witness_safeguarded_polyak`,
  `svmNonInterp_spsSafe_cesaro_le`, `svmNonInterp_clippedSps_cesaro_le`,
  `svmNonInterp_ima_cesaro_le`, `svmNonInterp_ima_last_le`,
  `svmNonInterp_emaFloor_cesaro_le`, `svmInterpLoss`, `svmInterpSubgrad`, `svmInterpMin`,
  `svmInterp_spsSafe_cesaro_le`, `svmInterp_loizouSps_cesaro_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_02342

open Optimization Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

/-! ### Support Vector Machine (SVM) hinge loss and subgradient oracle -/

section SvmHingeSeminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Individual Support Vector Machine (SVM) hinge loss `Optimization.hingeLoss (b * ⟪a, x⟫_ℝ)`
with feature vector `a : H` and scalar label `b : ℝ`. -/
noncomputable def svmHingeLoss (a : H) (b : ℝ) (x : H) : ℝ :=
  Optimization.hingeLoss (b * ⟪a, x⟫_ℝ)

theorem svmHingeLoss_def (a : H) (b : ℝ) (x : H) :
    svmHingeLoss a b x = max 0 (1 - b * ⟪a, x⟫_ℝ) := by rfl

theorem svmHingeLoss_eq_hingeLoss (a : H) (b : ℝ) (x : H) :
    svmHingeLoss a b x = Optimization.hingeLoss (b * ⟪a, x⟫_ℝ) := by rfl

@[simp, grind =]
theorem svmHingeLoss_zero_feature (b : ℝ) (x : H) : svmHingeLoss (0 : H) b x = 1 := by
  simp [svmHingeLoss_def]

@[simp, grind =]
theorem svmHingeLoss_zero_label (a x : H) : svmHingeLoss a 0 x = 1 := by
  simp [svmHingeLoss_def]

@[simp, grind =]
theorem svmHingeLoss_zero_point (a : H) (b : ℝ) : svmHingeLoss a b 0 = 1 := by
  simp [svmHingeLoss_def]

/-- Canonical subgradient selection `if b * ⟪a, x⟫_ℝ ≤ 1 then (-b) • a else 0` for
`svmHingeLoss a b` at `x : H`. -/
noncomputable def svmHingeSubgrad (a : H) (b : ℝ) (x : H) : H :=
  if b * ⟪a, x⟫_ℝ ≤ 1 then (-b) • a else 0

theorem svmHingeSubgrad_def (a : H) (b : ℝ) (x : H) :
    svmHingeSubgrad a b x = if b * ⟪a, x⟫_ℝ ≤ 1 then (-b) • a else 0 := by rfl

@[simp, grind =]
theorem svmHingeSubgrad_zero_feature (b : ℝ) (x : H) : svmHingeSubgrad (0 : H) b x = 0 := by
  simp [svmHingeSubgrad_def]

@[simp, grind =]
theorem svmHingeSubgrad_zero_label (a x : H) : svmHingeSubgrad a 0 x = 0 := by
  simp [svmHingeSubgrad_def]

@[simp, grind =]
theorem svmHingeSubgrad_zero_point (a : H) (b : ℝ) : svmHingeSubgrad a b 0 = (-b) • a := by
  simp [svmHingeSubgrad_def]

/-- `svmHingeLoss a b x` is nonnegative for all `a, b, x`. -/
theorem svmHingeLoss_nonneg (a : H) (b : ℝ) (x : H) : 0 ≤ svmHingeLoss a b x :=
  le_max_left 0 _

/-- `svmHingeLoss a b` is globally convex on `Set.univ`. -/
theorem convexOn_svmHingeLoss (a : H) (b : ℝ) : ConvexOn ℝ Set.univ (svmHingeLoss a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [svmHingeLoss_def, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have haff : 1 - b * (u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ) =
      u * (1 - b * ⟪a, x⟫_ℝ) + v * (1 - b * ⟪a, y⟫_ℝ) := by
    calc 1 - b * (u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ)
        = (u + v) - b * (u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ) := by rw [huv]
      _ = u * (1 - b * ⟪a, x⟫_ℝ) + v * (1 - b * ⟪a, y⟫_ℝ) := by ring
  rw [haff]
  exact max_le
    (add_nonneg (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _)))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv))

/-- `svmHingeLoss a b` is globally `(|b| * ‖a‖)`-Lipschitz on `H`. -/
theorem abs_svmHingeLoss_sub_le (a : H) (b : ℝ) (x y : H) :
    |svmHingeLoss a b x - svmHingeLoss a b y| ≤ (|b| * ‖a‖) * ‖x - y‖ := by
  rw [svmHingeLoss_eq_hingeLoss, svmHingeLoss_eq_hingeLoss]
  calc |Optimization.hingeLoss (b * ⟪a, x⟫_ℝ) - Optimization.hingeLoss (b * ⟪a, y⟫_ℝ)|
      ≤ |b * ⟪a, x⟫_ℝ - b * ⟪a, y⟫_ℝ| := Optimization.abs_hingeLoss_sub_le _ _
    _ = |b| * |⟪a, x - y⟫_ℝ| := by rw [← mul_sub, abs_mul, inner_sub_right]
    _ ≤ |b| * (‖a‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a (x - y)) (abs_nonneg b)
    _ = (|b| * ‖a‖) * ‖x - y‖ := by ring

/-- For every `x : H` (including points on the non-smooth kink `b * ⟪a, x⟫_ℝ = 1`),
`svmHingeSubgrad a b x` belongs to `hilbertSubdiff (svmHingeLoss a b) x`. -/
theorem svmHingeSubgrad_mem_hilbertSubdiff (a : H) (b : ℝ) (x : H) :
    svmHingeSubgrad a b x ∈ hilbertSubdiff (svmHingeLoss a b) x := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  rw [svmHingeSubgrad_def]
  split_ifs with hle
  · have hx : svmHingeLoss a b x = 1 - b * ⟪a, x⟫_ℝ := by
      rw [svmHingeLoss_def, max_eq_right (sub_nonneg.mpr hle)]
    rw [hx, svmHingeLoss_def, real_inner_smul_left, inner_sub_right]
    linarith [le_max_right (0 : ℝ) (1 - b * ⟪a, y⟫_ℝ)]
  · push Not at hle
    have hx : svmHingeLoss a b x = 0 := by
      rw [svmHingeLoss_def, max_eq_left (by linarith)]
    rw [hx, inner_zero_left, add_zero]
    exact svmHingeLoss_nonneg a b y

end SvmHingeSeminormed

section SvmHingeNormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma not_differentiableAt_max_zero_neg :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max (0 : ℝ) (-t)) 0 := by
  intro hd
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ max (0 : ℝ) (-t)) 0 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
      (fun t ht ↦ ?_) (by simp)
    exact max_eq_left (neg_nonpos.mpr ht)
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ max (0 : ℝ) (-t)) (-1) (Set.Iic 0) 0 := by
    refine ((hasDerivWithinAt_id (0 : ℝ) (Set.Iic (0 : ℝ))).neg).congr (fun t ht ↦ ?_) (by simp)
    exact max_eq_right (neg_nonneg.mpr ht)
  have heq0 : deriv (fun t : ℝ ↦ max (0 : ℝ) (-t)) 0 = 0 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Ici 0).eq Set.self_mem_Ici hd.hasDerivAt.hasDerivWithinAt hpos)
  have heq1 : deriv (fun t : ℝ ↦ max (0 : ℝ) (-t)) 0 = -1 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Iic 0).eq Set.self_mem_Iic hd.hasDerivAt.hasDerivWithinAt hneg)
  linarith

/-- `svmHingeLoss a b` is not Fréchet differentiable at any point `x : H` on the active kink
hyperplane `b * ⟪a, x⟫_ℝ = 1`. -/
theorem not_differentiableAt_svmHingeLoss_of_mul_inner_eq_one {a x : H} {b : ℝ}
    (hx : b * ⟪a, x⟫_ℝ = 1) :
    ¬ DifferentiableAt ℝ (svmHingeLoss a b) x := by
  intro hd
  have hb : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hx
  have ha : a ≠ 0 := fun ha0 ↦ by simp [ha0] at hx
  have hnorm_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  set v : H := (b * ‖a‖ ^ 2)⁻¹ • a
  have hv_inner : b * ⟪a, v⟫_ℝ = 1 := by
    simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hb, hnorm_sq]
  let γ : ℝ → H := fun t ↦ x + t • v
  have hγ_deriv : HasDerivAt γ v 0 := by
    dsimp only [γ]
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hγ0 : γ 0 = x := by simp [γ]
  have hcomp_diff : DifferentiableAt ℝ (svmHingeLoss a b ∘ γ) 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt hγ_deriv hγ0.symm).differentiableAt
  have hcomp_eq : svmHingeLoss a b ∘ γ = fun t : ℝ ↦ max (0 : ℝ) (-t) := by
    ext t
    simp only [Function.comp_apply, γ, svmHingeLoss_def, inner_add_right, real_inner_smul_right]
    have hval : 1 - b * (⟪a, x⟫_ℝ + t * ⟪a, v⟫_ℝ) = -t := by
      calc 1 - b * (⟪a, x⟫_ℝ + t * ⟪a, v⟫_ℝ)
          = 1 - (b * ⟪a, x⟫_ℝ + t * (b * ⟪a, v⟫_ℝ)) := by ring
        _ = -t := by rw [hx, hv_inner]; ring
    rw [hval]
  rw [hcomp_eq] at hcomp_diff
  exact not_differentiableAt_max_zero_neg hcomp_diff

/-- For nonzero feature vector `a ≠ 0` and nonzero label `b ≠ 0`, the canonical kink point
`x_kink = (b * ‖a‖ ^ 2)⁻¹ • a` satisfies `b * ⟪a, x_kink⟫_ℝ = 1` and `svmHingeLoss a b` is not
Fréchet differentiable at `x_kink`. -/
theorem not_differentiableAt_svmHingeLoss_kink {a : H} {b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    b * ⟪a, (b * ‖a‖ ^ 2)⁻¹ • a⟫_ℝ = 1 ∧
      ¬ DifferentiableAt ℝ (svmHingeLoss a b) ((b * ‖a‖ ^ 2)⁻¹ • a) := by
  have hnorm_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hkink : b * ⟪a, (b * ‖a‖ ^ 2)⁻¹ • a⟫_ℝ = 1 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hb, hnorm_sq]
  exact ⟨hkink, not_differentiableAt_svmHingeLoss_of_mul_inner_eq_one hkink⟩

end SvmHingeNormed

/-! ### Concrete non-interpolated 2D SVM benchmark (`0 < spsVariance`) -/

section NonInterpolatedSvmBenchmark

/-- Concrete two-sample non-interpolated SVM hinge-loss family on `EuclideanSpace ℝ (Fin 2)` with
opposing unit features `e_0` and `-e_0` and positive labels `b_0 = b_1 = 1`. -/
noncomputable def svmNonInterpLoss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  Fin.cases (svmHingeLoss (EuclideanSpace.single 0 1) 1)
    (fun _ ↦ svmHingeLoss (-EuclideanSpace.single 0 1) 1)

theorem svmNonInterpLoss_def :
    svmNonInterpLoss =
      Fin.cases (svmHingeLoss (EuclideanSpace.single 0 1) 1)
        (fun _ ↦ svmHingeLoss (-EuclideanSpace.single 0 1) 1) := by rfl

@[simp, grind =]
theorem svmNonInterpLoss_zero (x : EuclideanSpace ℝ (Fin 2)) :
    svmNonInterpLoss 0 x = svmHingeLoss (EuclideanSpace.single 0 1) 1 x := by rfl

@[simp, grind =]
theorem svmNonInterpLoss_one (x : EuclideanSpace ℝ (Fin 2)) :
    svmNonInterpLoss 1 x = svmHingeLoss (-EuclideanSpace.single 0 1) 1 x := by rfl

/-- Canonical subgradient oracle paired with `svmNonInterpLoss` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def svmNonInterpSubgrad :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Fin.cases (svmHingeSubgrad (EuclideanSpace.single 0 1) 1)
    (fun _ ↦ svmHingeSubgrad (-EuclideanSpace.single 0 1) 1)

theorem svmNonInterpSubgrad_def :
    svmNonInterpSubgrad =
      Fin.cases (svmHingeSubgrad (EuclideanSpace.single 0 1) 1)
        (fun _ ↦ svmHingeSubgrad (-EuclideanSpace.single 0 1) 1) := by rfl

@[simp, grind =]
theorem svmNonInterpSubgrad_zero (x : EuclideanSpace ℝ (Fin 2)) :
    svmNonInterpSubgrad 0 x = svmHingeSubgrad (EuclideanSpace.single 0 1) 1 x := by rfl

@[simp, grind =]
theorem svmNonInterpSubgrad_one (x : EuclideanSpace ℝ (Fin 2)) :
    svmNonInterpSubgrad 1 x = svmHingeSubgrad (-EuclideanSpace.single 0 1) 1 x := by rfl

private lemma e0_fin2_ne_zero :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma svmNonInterpLoss_convex (i : Fin 2) :
    ConvexOn ℝ Set.univ (svmNonInterpLoss i) := by
  fin_cases i <;> exact convexOn_svmHingeLoss _ _

private lemma svmNonInterpLoss_lip (i : Fin 2) (u v : EuclideanSpace ℝ (Fin 2)) :
    |svmNonInterpLoss i u - svmNonInterpLoss i v| ≤ (1 : ℝ) * ‖u - v‖ := by
  fin_cases i
  · simpa using abs_svmHingeLoss_sub_le (EuclideanSpace.single 0 (1 : ℝ)) 1 u v
  · simpa using abs_svmHingeLoss_sub_le (-EuclideanSpace.single 0 (1 : ℝ)) 1 u v

private lemma svmNonInterpLoss_nonneg (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    (0 : ℝ) ≤ svmNonInterpLoss i u := by
  fin_cases i <;> exact svmHingeLoss_nonneg _ _ u

private lemma svmNonInterpSubgrad_mem (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    svmNonInterpSubgrad i u ∈ hilbertSubdiff (svmNonInterpLoss i) u := by
  fin_cases i <;> exact svmHingeSubgrad_mem_hilbertSubdiff _ _ u

/-- At `x = 0`, the empirical risk of `svmNonInterpLoss` equals `1`. -/
@[simp, grind =]
theorem empiricalRisk_svmNonInterpLoss_zero : empiricalRisk svmNonInterpLoss 0 = 1 := by
  rw [empiricalRisk_def, Fin.sum_univ_two, svmNonInterpLoss_zero, svmNonInterpLoss_one,
    svmHingeLoss_def, svmHingeLoss_def]
  norm_num

/-- The origin `0` is a global minimizer of `empiricalRisk svmNonInterpLoss` on `Set.univ` (with
minimum value `empiricalRisk svmNonInterpLoss 0 = 1`). -/
theorem isMinOn_empiricalRisk_svmNonInterpLoss_zero :
    IsMinOn (empiricalRisk svmNonInterpLoss) Set.univ 0 := by
  rw [isMinOn_iff]
  intro x _
  set s : ℝ := ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ
  rw [empiricalRisk_svmNonInterpLoss_zero, empiricalRisk_def, Fin.sum_univ_two,
    svmNonInterpLoss_zero, svmNonInterpLoss_one, svmHingeLoss_def, svmHingeLoss_def, inner_neg_left]
  linarith [le_max_right (0 : ℝ) (1 - 1 * s), le_max_right (0 : ℝ) (1 - 1 * -s)]

/-- Relative to component lower bounds `ℓ = 0` at the global minimizer `xStar = 0`,
`svmNonInterpLoss` has strictly positive variance
`spsVariance svmNonInterpLoss (fun _ ↦ 0) 0 = 1`. -/
@[simp, grind =]
theorem spsVariance_svmNonInterpLoss_eq_one :
    spsVariance svmNonInterpLoss (fun _ ↦ 0) 0 = 1 := by
  rw [spsVariance_def, Fin.sum_univ_two, svmNonInterpLoss_zero, svmNonInterpLoss_one,
    svmHingeLoss_def, svmHingeLoss_def]
  norm_num

/-- `svmNonInterpLoss` is strictly non-interpolated (`0 < spsVariance`). -/
theorem spsVariance_svmNonInterpLoss_pos :
    0 < spsVariance svmNonInterpLoss (fun _ ↦ 0) 0 := by
  rw [spsVariance_svmNonInterpLoss_eq_one]
  exact zero_lt_one

/-- Both components of `svmNonInterpLoss` are genuinely non-smooth (not globally Fréchet
differentiable on `EuclideanSpace ℝ (Fin 2)`). -/
theorem not_differentiable_svmNonInterpLoss (i : Fin 2) :
    ¬ Differentiable ℝ (svmNonInterpLoss i) := by
  intro hd
  fin_cases i
  · exact (not_differentiableAt_svmHingeLoss_kink e0_fin2_ne_zero one_ne_zero).2 (hd _)
  · exact (not_differentiableAt_svmHingeLoss_kink (neg_ne_zero.mpr e0_fin2_ne_zero)
      one_ne_zero).2 (hd _)

/-- **Joint standing-hypothesis non-vacuity witness**: constructs a nontrivial non-smooth
non-interpolated finite-sum optimization instance on `EuclideanSpace ℝ (Fin 2)` over the canonical
product probability space `(ℕ → Fin 2, uniformSampleMeasure 2)` satisfying all standing and local
hypotheses of the safeguarded SPS, adaptive clipped SSM, and safeguarded IMA convergence
guarantees simultaneously (global convexity, `G`-Lipschitz continuity with `G > 0`, lower bounds
`ℓ i ≤ f i x`, global minimizer `xStar`, subgradient selection `g i x ∈ hilbertSubdiff (f i) x`,
genuine non-differentiability of every component, safeguard `M > 0`, nontrivial initial gap
`x₀ ≠ xStar`, strictly positive variance `0 < spsVariance`, nonnegative antitone momentum `lam`,
horizon `0 < T`, and i.i.d. uniform coordinate sampling). -/
theorem exists_joint_witness_safeguarded_polyak :
    let μ := uniformSampleMeasure 2
    let ξ : ℕ → (ℕ → Fin 2) → Fin 2 := fun s ω ↦ ω s
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ℓ : Fin 2 → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar x₀ : EuclideanSpace ℝ (Fin 2))
      (G M : ℝ)
      (lam : ℕ → ℝ)
      (T : ℕ),
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖) ∧
      (∀ i u, ℓ i ≤ f i u) ∧
      IsMinOn (empiricalRisk f) Set.univ xStar ∧
      (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
      (∀ i, ¬ Differentiable ℝ (f i)) ∧
      0 < G ∧ 0 < M ∧ x₀ ≠ xStar ∧ 0 < T ∧
      0 < spsVariance f ℓ xStar ∧
      (∀ t, 0 ≤ lam t) ∧
      Antitone lam ∧
      (∀ s, Measurable (ξ s)) ∧
      ProbabilityTheory.iIndepFun ξ μ ∧
      (∀ s (i : Fin 2), μ (ξ s ⁻¹' {i}) = (2 : ℝ≥0∞)⁻¹) := by
  exact ⟨svmNonInterpLoss, fun _ ↦ 0, svmNonInterpSubgrad, 0, EuclideanSpace.single 0 1, 1, 1,
    fun _ ↦ 9, 2, svmNonInterpLoss_convex, svmNonInterpLoss_lip, svmNonInterpLoss_nonneg,
    isMinOn_empiricalRisk_svmNonInterpLoss_zero, svmNonInterpSubgrad_mem,
    not_differentiable_svmNonInterpLoss, zero_lt_one, zero_lt_one, e0_fin2_ne_zero,
    Nat.succ_pos 1, spsVariance_svmNonInterpLoss_pos, fun _ ↦ by norm_num, antitone_const,
    measurable_sampleCoord 2, iIndepFun_sampleCoord 2, uniformSampleMeasure_coord_singleton 2⟩

/-- End-to-end Cesàro convergence of `spsSafeIter` on the non-interpolated 2D SVM hinge-loss
benchmark over `uniformSampleMeasure 2`: for any safeguard `0 < M`, initial point `x₀`, and horizon
`0 < T`, expected Cesàro suboptimality is bounded by
`√(max 1 M) * ‖x₀‖ / √T + √(max 1 M / M)`. -/
theorem svmNonInterp_spsSafe_cesaro_le {M : ℝ} (hM : 0 < M)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk svmNonInterpLoss
        (iterateAvg (fun t ↦ spsSafeIter M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
          (fun s ω' ↦ ω' s) x₀ t ω) T) -
        empiricalRisk svmNonInterpLoss 0) ∂uniformSampleMeasure 2 ≤
      Real.sqrt (max 1 M) * ‖x₀‖ / Real.sqrt T + Real.sqrt (max 1 M / M) := by
  have h := integral_empiricalRisk_spsSafeIter_cesaro_le
    (μ := uniformSampleMeasure 2) (f := svmNonInterpLoss) (ℓ := fun _ ↦ 0)
    (g := svmNonInterpSubgrad) (xStar := 0) (G := 1) (M := M) (ξ := fun s ω ↦ ω s)
    x₀ svmNonInterpLoss_convex svmNonInterpLoss_lip svmNonInterpLoss_nonneg
    svmNonInterpSubgrad_mem hM (measurable_sampleCoord 2) (iIndepFun_sampleCoord 2)
    (uniformSampleMeasure_coord_singleton 2) hT
  simpa using h

/-- End-to-end Cesàro convergence of adaptive clipped SSM (`clippedSpsIter`) on the
non-interpolated 2D SVM hinge-loss benchmark over `uniformSampleMeasure 2` for any clipping
threshold `0 < c`, initial point `x₀`, and horizon `0 < T`. -/
theorem svmNonInterp_clippedSps_cesaro_le {c : ℝ} (hc : 0 < c)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk svmNonInterpLoss
        (iterateAvg (fun t ↦ clippedSpsIter c svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
          (fun s ω' ↦ ω' s) x₀ t ω) T) -
        empiricalRisk svmNonInterpLoss 0) ∂uniformSampleMeasure 2 ≤
      Real.sqrt (max 1 (c ^ 2)) * ‖x₀‖ / Real.sqrt T +
        Real.sqrt (max 1 (c ^ 2) / c ^ 2) := by
  have h := integral_empiricalRisk_clippedSpsIter_cesaro_le
    (μ := uniformSampleMeasure 2) (f := svmNonInterpLoss) (ℓ := fun _ ↦ 0)
    (g := svmNonInterpSubgrad) (xStar := 0) (G := 1) (c := c) (ξ := fun s ω ↦ ω s)
    x₀ svmNonInterpLoss_convex svmNonInterpLoss_lip svmNonInterpLoss_nonneg
    svmNonInterpSubgrad_mem hc (measurable_sampleCoord 2) (iIndepFun_sampleCoord 2)
    (uniformSampleMeasure_coord_singleton 2) hT
  simpa using h

/-- End-to-end Cesàro + Bregman convergence of safeguarded IMA (`imaIterX`) with constant momentum
`lam = fun _ ↦ 9` (heavy-ball parameter `β = 0.9`) on the non-interpolated 2D SVM hinge-loss
benchmark over `uniformSampleMeasure 2`. -/
theorem svmNonInterp_ima_cesaro_le {M : ℝ} (hM : 0 < M)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℕ} (hT : 0 < T) :
    (∫ ω, (empiricalRisk svmNonInterpLoss
        (iterateAvg (fun t ↦ imaIterX M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
          (fun _ ↦ 9) (fun s ω' ↦ ω' s) x₀ t ω) T) -
        empiricalRisk svmNonInterpLoss 0) ∂uniformSampleMeasure 2) +
      (∑ t ∈ Finset.range T, ((9 : ℝ) / T) *
        ∫ ω, subgradBregmanDiv (empiricalRisk svmNonInterpLoss)
          (avgSubgrad svmNonInterpSubgrad
            (imaIterX M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
              (fun _ ↦ 9) (fun s ω' ↦ ω' s) x₀ t ω))
          (imaIterXPrev M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
            (fun _ ↦ 9) (fun s ω' ↦ ω' s) x₀ t ω)
          (imaIterX M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
            (fun _ ↦ 9) (fun s ω' ↦ ω' s) x₀ t ω) ∂uniformSampleMeasure 2) ≤
      Real.sqrt (max 1 M) * ‖x₀‖ / Real.sqrt T +
        9 * (empiricalRisk svmNonInterpLoss x₀ - empiricalRisk svmNonInterpLoss 0) / T +
        Real.sqrt (max 1 M / M) := by
  have h := integral_empiricalRisk_imaIterX_cesaro_add_bregman_le
    (μ := uniformSampleMeasure 2) (f := svmNonInterpLoss) (ℓ := fun _ ↦ 0)
    (g := svmNonInterpSubgrad) (xStar := 0) (G := 1) (M := M) (lam := fun _ ↦ 9)
    (ξ := fun s ω ↦ ω s) x₀ svmNonInterpLoss_convex svmNonInterpLoss_lip
    svmNonInterpLoss_nonneg isMinOn_empiricalRisk_svmNonInterpLoss_zero
    svmNonInterpSubgrad_mem hM (fun _ ↦ by norm_num) antitone_const
    (measurable_sampleCoord 2) (iIndepFun_sampleCoord 2)
    (uniformSampleMeasure_coord_singleton 2) hT
  simpa only [one_pow, sub_zero, spsVariance_svmNonInterpLoss_eq_one, mul_one] using h

/-- End-to-end last-iterate + Bregman convergence of safeguarded IMA (`imaIterX`) with linear
momentum schedule `lam = fun t : ℕ ↦ (t : ℝ)` on the non-interpolated 2D SVM hinge-loss benchmark
over `uniformSampleMeasure 2`. -/
theorem svmNonInterp_ima_last_le {M : ℝ} (hM : 0 < M)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℕ} (hT : 0 < T) :
    (∫ ω, (empiricalRisk svmNonInterpLoss
        (imaIterX M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
          (fun t : ℕ ↦ (t : ℝ)) (fun s ω' ↦ ω' s) x₀ (T - 1) ω) -
        empiricalRisk svmNonInterpLoss 0) ∂uniformSampleMeasure 2) +
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (t : ℝ) *
        ∫ ω, subgradBregmanDiv (empiricalRisk svmNonInterpLoss)
          (avgSubgrad svmNonInterpSubgrad
            (imaIterX M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
              (fun s : ℕ ↦ (s : ℝ)) (fun s ω' ↦ ω' s) x₀ t ω))
          (imaIterXPrev M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
            (fun s : ℕ ↦ (s : ℝ)) (fun s ω' ↦ ω' s) x₀ t ω)
          (imaIterX M svmNonInterpLoss (fun _ ↦ 0) svmNonInterpSubgrad
            (fun s : ℕ ↦ (s : ℝ)) (fun s ω' ↦ ω' s) x₀ t ω) ∂uniformSampleMeasure 2) ≤
      Real.sqrt (max 1 M) * ‖x₀‖ / Real.sqrt T + Real.sqrt (max 1 M / M) := by
  have h := integral_empiricalRisk_imaIterX_last_add_bregman_le
    (μ := uniformSampleMeasure 2) (f := svmNonInterpLoss) (ℓ := fun _ ↦ 0)
    (g := svmNonInterpSubgrad) (xStar := 0) (G := 1) (M := M) (ξ := fun s ω ↦ ω s)
    x₀ svmNonInterpLoss_lip svmNonInterpLoss_nonneg
    isMinOn_empiricalRisk_svmNonInterpLoss_zero svmNonInterpSubgrad_mem hM
    (measurable_sampleCoord 2) (iIndepFun_sampleCoord 2)
    (uniformSampleMeasure_coord_singleton 2) hT
  simpa only [one_pow, sub_zero, spsVariance_svmNonInterpLoss_eq_one, mul_one] using h

/-- End-to-end Cesàro convergence of floored EMA-safeguard SPS (`emaFloorIter`) on the
non-interpolated 2D SVM hinge-loss benchmark over `uniformSampleMeasure 2`. -/
theorem svmNonInterp_emaFloor_cesaro_le {m M₀ β : ℝ} (hm : 0 < m) (hM₀ : m ≤ M₀)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk svmNonInterpLoss
        (iterateAvg (fun t ↦ emaFloorIter m β M₀ svmNonInterpLoss (fun _ ↦ 0)
          svmNonInterpSubgrad (fun s ω' ↦ ω' s) x₀ t ω) T) -
        empiricalRisk svmNonInterpLoss 0) ∂uniformSampleMeasure 2 ≤
      Real.sqrt (max 1 M₀) * ‖x₀‖ / Real.sqrt T + Real.sqrt (max 1 M₀ / m) := by
  have h := integral_empiricalRisk_emaFloorIter_cesaro_le
    (μ := uniformSampleMeasure 2) (f := svmNonInterpLoss) (ℓ := fun _ ↦ 0)
    (g := svmNonInterpSubgrad) (xStar := 0) (G := 1) (m := m) (β := β) (M₀ := M₀)
    (ξ := fun s ω ↦ ω s) x₀ svmNonInterpLoss_convex svmNonInterpLoss_lip svmNonInterpLoss_nonneg
    svmNonInterpSubgrad_mem hm hM₀ hβ0 hβ1 (measurable_sampleCoord 2) (iIndepFun_sampleCoord 2)
    (uniformSampleMeasure_coord_singleton 2) hT
  simpa only [one_pow, sub_zero, spsVariance_svmNonInterpLoss_eq_one, mul_one] using h

end NonInterpolatedSvmBenchmark

/-! ### Concrete interpolated 2D SVM benchmark (`spsVariance = 0`) -/

section InterpolatedSvmBenchmark

/-- Concrete two-sample interpolated SVM hinge-loss family on `EuclideanSpace ℝ (Fin 2)` with
orthogonal unit features `e_0` and `e_1` and labels `b_0 = b_1 = 1`. -/
noncomputable def svmInterpLoss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  Fin.cases (svmHingeLoss (EuclideanSpace.single 0 1) 1)
    (fun _ ↦ svmHingeLoss (EuclideanSpace.single 1 1) 1)

theorem svmInterpLoss_def :
    svmInterpLoss =
      Fin.cases (svmHingeLoss (EuclideanSpace.single 0 1) 1)
        (fun _ ↦ svmHingeLoss (EuclideanSpace.single 1 1) 1) := by rfl

@[simp, grind =]
theorem svmInterpLoss_zero (x : EuclideanSpace ℝ (Fin 2)) :
    svmInterpLoss 0 x = svmHingeLoss (EuclideanSpace.single 0 1) 1 x := by rfl

@[simp, grind =]
theorem svmInterpLoss_one (x : EuclideanSpace ℝ (Fin 2)) :
    svmInterpLoss 1 x = svmHingeLoss (EuclideanSpace.single 1 1) 1 x := by rfl

/-- Canonical subgradient oracle paired with `svmInterpLoss` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def svmInterpSubgrad :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Fin.cases (svmHingeSubgrad (EuclideanSpace.single 0 1) 1)
    (fun _ ↦ svmHingeSubgrad (EuclideanSpace.single 1 1) 1)

theorem svmInterpSubgrad_def :
    svmInterpSubgrad =
      Fin.cases (svmHingeSubgrad (EuclideanSpace.single 0 1) 1)
        (fun _ ↦ svmHingeSubgrad (EuclideanSpace.single 1 1) 1) := by rfl

@[simp, grind =]
theorem svmInterpSubgrad_zero (x : EuclideanSpace ℝ (Fin 2)) :
    svmInterpSubgrad 0 x = svmHingeSubgrad (EuclideanSpace.single 0 1) 1 x := by rfl

@[simp, grind =]
theorem svmInterpSubgrad_one (x : EuclideanSpace ℝ (Fin 2)) :
    svmInterpSubgrad 1 x = svmHingeSubgrad (EuclideanSpace.single 1 1) 1 x := by rfl

/-- Joint interpolating minimizer `e_0 + e_1` of `svmInterpLoss`, lying simultaneously on the
active kink hyperplanes of both hinge components. -/
noncomputable def svmInterpMin : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

theorem svmInterpMin_def :
    svmInterpMin = EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by rfl

private lemma inner_e0_svmInterpMin :
    ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), svmInterpMin⟫_ℝ = 1 := by
  simp [svmInterpMin_def, EuclideanSpace.inner_single_left]

private lemma inner_e1_svmInterpMin :
    ⟪(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)), svmInterpMin⟫_ℝ = 1 := by
  simp [svmInterpMin_def, EuclideanSpace.inner_single_left]

private lemma svmInterpLoss_convex (i : Fin 2) :
    ConvexOn ℝ Set.univ (svmInterpLoss i) := by
  fin_cases i <;> exact convexOn_svmHingeLoss _ _

private lemma svmInterpLoss_lip (i : Fin 2) (u v : EuclideanSpace ℝ (Fin 2)) :
    |svmInterpLoss i u - svmInterpLoss i v| ≤ (1 : ℝ) * ‖u - v‖ := by
  fin_cases i
  · simpa using abs_svmHingeLoss_sub_le (EuclideanSpace.single 0 (1 : ℝ)) 1 u v
  · simpa using abs_svmHingeLoss_sub_le (EuclideanSpace.single 1 (1 : ℝ)) 1 u v

private lemma svmInterpLoss_nonneg (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    (0 : ℝ) ≤ svmInterpLoss i u := by
  fin_cases i <;> exact svmHingeLoss_nonneg _ _ u

private lemma svmInterpSubgrad_mem (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    svmInterpSubgrad i u ∈ hilbertSubdiff (svmInterpLoss i) u := by
  fin_cases i <;> exact svmHingeSubgrad_mem_hilbertSubdiff _ _ u

/-- Both components of `svmInterpLoss` vanish at `svmInterpMin`. -/
@[simp, grind =]
theorem svmInterpLoss_svmInterpMin (i : Fin 2) : svmInterpLoss i svmInterpMin = 0 := by
  fin_cases i
  · simp [svmHingeLoss_def, inner_e0_svmInterpMin]
  · simp [svmHingeLoss_def, inner_e1_svmInterpMin]

@[simp, grind =]
theorem empiricalRisk_svmInterpLoss_svmInterpMin :
    empiricalRisk svmInterpLoss svmInterpMin = 0 := by
  rw [empiricalRisk_def, Fin.sum_univ_two]
  simp

/-- `svmInterpMin` is a global minimizer of `empiricalRisk svmInterpLoss` on `Set.univ`. -/
theorem isMinOn_empiricalRisk_svmInterpLoss_svmInterpMin :
    IsMinOn (empiricalRisk svmInterpLoss) Set.univ svmInterpMin := by
  rw [isMinOn_iff]
  intro x _
  rw [empiricalRisk_svmInterpLoss_svmInterpMin, empiricalRisk_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ svmInterpLoss_nonneg i x) (by positivity)

/-- Both hinge kinks are active at the interpolating minimizer `svmInterpMin`: neither component of
`svmInterpLoss` is Fréchet differentiable at `svmInterpMin`. -/
theorem not_differentiableAt_svmInterpLoss_svmInterpMin (i : Fin 2) :
    ¬ DifferentiableAt ℝ (svmInterpLoss i) svmInterpMin := by
  fin_cases i
  · exact not_differentiableAt_svmHingeLoss_of_mul_inner_eq_one (by simp [inner_e0_svmInterpMin])
  · exact not_differentiableAt_svmHingeLoss_of_mul_inner_eq_one (by simp [inner_e1_svmInterpMin])

/-- `svmInterpLoss` satisfies exact interpolation at `svmInterpMin` with respect to `ℓ = 0`:
`spsVariance svmInterpLoss (fun _ ↦ 0) svmInterpMin = 0`. -/
@[simp, grind =]
theorem spsVariance_svmInterpLoss_eq_zero :
    spsVariance svmInterpLoss (fun _ ↦ 0) svmInterpMin = 0 :=
  spsVariance_eq_zero_iff.mpr svmInterpLoss_svmInterpMin

/-- End-to-end exact `O(1 / √T)` Cesàro convergence of `spsSafeIter` on the interpolated 2D SVM
hinge-loss benchmark over `uniformSampleMeasure 2` with zero asymptotic neighborhood. -/
theorem svmInterp_spsSafe_cesaro_le {M : ℝ} (hM : 0 < M)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk svmInterpLoss
        (iterateAvg (fun t ↦ spsSafeIter M svmInterpLoss (fun _ ↦ 0) svmInterpSubgrad
          (fun s ω' ↦ ω' s) x₀ t ω) T) -
        empiricalRisk svmInterpLoss svmInterpMin) ∂uniformSampleMeasure 2 ≤
      Real.sqrt (max 1 M) * ‖x₀ - svmInterpMin‖ / Real.sqrt T := by
  have h := integral_empiricalRisk_spsSafeIter_cesaro_le_of_interpolated
    (μ := uniformSampleMeasure 2) (f := svmInterpLoss) (ℓ := fun _ ↦ 0)
    (g := svmInterpSubgrad) (xStar := svmInterpMin) (G := 1) (M := M) (ξ := fun s ω ↦ ω s)
    x₀ svmInterpLoss_convex svmInterpLoss_lip svmInterpLoss_nonneg svmInterpSubgrad_mem
    svmInterpLoss_svmInterpMin hM (measurable_sampleCoord 2) (iIndepFun_sampleCoord 2)
    (uniformSampleMeasure_coord_singleton 2) hT
  simpa only [one_pow] using h

/-- End-to-end `O(1 / √T)` Cesàro convergence of uncapped `loizouSpsIter` on the interpolated 2D
SVM hinge-loss benchmark over `uniformSampleMeasure 2`. -/
theorem svmInterp_loizouSps_cesaro_le
    (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk svmInterpLoss
        (iterateAvg (fun t ↦ loizouSpsIter svmInterpLoss (fun _ ↦ 0) svmInterpSubgrad
          (fun s ω' ↦ ω' s) x₀ t ω) T) -
        empiricalRisk svmInterpLoss svmInterpMin) ∂uniformSampleMeasure 2 ≤
      ‖x₀ - svmInterpMin‖ / Real.sqrt T := by
  have h := integral_empiricalRisk_loizouSpsIter_cesaro_le
    (μ := uniformSampleMeasure 2) (f := svmInterpLoss) (ℓ := fun _ ↦ 0)
    (g := svmInterpSubgrad) (xStar := svmInterpMin) (G := 1) (ξ := fun s ω ↦ ω s)
    x₀ svmInterpLoss_convex svmInterpLoss_lip zero_le_one svmInterpLoss_nonneg
    svmInterpSubgrad_mem svmInterpLoss_svmInterpMin (measurable_sampleCoord 2)
    (iIndepFun_sampleCoord 2) (uniformSampleMeasure_coord_singleton 2) hT
  simpa only [one_mul] using h

end InterpolatedSvmBenchmark

/-! ### Phase-retrieval loss, non-convexity, and smooth-locus gradient formula -/

section PhaseRetrievalSeminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Individual non-smooth phase-retrieval loss `|⟪a, x⟫_ℝ ^ 2 - b|` with sensing vector `a : H` and
quadratic measurement `b : ℝ`. -/
noncomputable def phaseRetrievalLoss (a : H) (b : ℝ) (x : H) : ℝ :=
  |⟪a, x⟫_ℝ ^ 2 - b|

theorem phaseRetrievalLoss_def (a : H) (b : ℝ) (x : H) :
    phaseRetrievalLoss a b x = |⟪a, x⟫_ℝ ^ 2 - b| := by rfl

@[simp, grind =]
theorem phaseRetrievalLoss_zero_feature (b : ℝ) (x : H) :
    phaseRetrievalLoss (0 : H) b x = |b| := by
  simp [phaseRetrievalLoss_def]

@[simp, grind =]
theorem phaseRetrievalLoss_zero_point (a : H) (b : ℝ) :
    phaseRetrievalLoss a b 0 = |b| := by
  simp [phaseRetrievalLoss_def]

@[simp, grind =]
theorem phaseRetrievalLoss_zero_label (a x : H) :
    phaseRetrievalLoss a 0 x = ⟪a, x⟫_ℝ ^ 2 := by
  rw [phaseRetrievalLoss_def, sub_zero, abs_of_nonneg (sq_nonneg _)]

/-- `phaseRetrievalLoss a b x` is nonnegative for all `a, b, x`. -/
theorem phaseRetrievalLoss_nonneg (a : H) (b : ℝ) (x : H) :
    0 ≤ phaseRetrievalLoss a b x :=
  abs_nonneg _

/-- Quadratic-sign phase-retrieval gradient formula
`(2 * ⟪a, x⟫_ℝ * (SignType.sign (⟪a, x⟫_ℝ ^ 2 - b) : ℝ)) • a`, evaluating `SignType.sign` on the
quadratic residual `⟪a, x⟫_ℝ ^ 2 - b`. -/
noncomputable def phaseRetrievalGrad (a : H) (b : ℝ) (x : H) : H :=
  (2 * ⟪a, x⟫_ℝ * (SignType.sign (⟪a, x⟫_ℝ ^ 2 - b) : ℝ)) • a

theorem phaseRetrievalGrad_def (a : H) (b : ℝ) (x : H) :
    phaseRetrievalGrad a b x =
      (2 * ⟪a, x⟫_ℝ * (SignType.sign (⟪a, x⟫_ℝ ^ 2 - b) : ℝ)) • a := by rfl

end PhaseRetrievalSeminormed

section PhaseRetrievalCalculus

/-- The quadratic-measurement loss `phaseRetrievalLoss e_0 1` on `EuclideanSpace ℝ (Fin 2)` is not
convex on `Set.univ`. -/
theorem not_convexOn_phaseRetrievalLoss_fin2 :
    ¬ ConvexOn ℝ Set.univ
      (phaseRetrievalLoss (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hconv
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hmid := hconv.2 (Set.mem_univ (-e₀)) (Set.mem_univ e₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsum : (1 / 2 : ℝ) • (-e₀) + (1 / 2 : ℝ) • e₀ = 0 := by module
  have hneg : phaseRetrievalLoss e₀ 1 (-e₀) = 0 := by
    simp [phaseRetrievalLoss_def, e₀]
  have hpos : phaseRetrievalLoss e₀ 1 e₀ = 0 := by
    simp [phaseRetrievalLoss_def, e₀]
  rw [hsum, phaseRetrievalLoss_zero_point, hneg, hpos] at hmid
  norm_num at hmid

/-- On any real Hilbert space `H`, whenever `x` lies off the quadratic kink set
(`⟪a, x⟫_ℝ ^ 2 ≠ b`), `phaseRetrievalLoss a b` has Hilbert gradient `phaseRetrievalGrad a b x`
at `x`. -/
theorem hasGradientAt_phaseRetrievalLoss_of_sq_ne
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a : H} {b : ℝ} {x : H} (h : ⟪a, x⟫_ℝ ^ 2 ≠ b) :
    HasGradientAt (phaseRetrievalLoss a b) (phaseRetrievalGrad a b x) x := by
  let L : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H a
  set u₀ : ℝ := L x
  have hu₀_eq : u₀ = ⟪a, x⟫_ℝ := InnerProductSpace.toDual_apply_apply
  have hsub_ne : u₀ ^ 2 - b ≠ 0 := sub_ne_zero.mpr (hu₀_eq ▸ h)
  set c : ℝ := 2 * u₀ * (SignType.sign (u₀ ^ 2 - b) : ℝ)
  have hquad : HasDerivAt (fun u : ℝ ↦ u ^ 2 - b) (2 * u₀) u₀ := by
    simpa [pow_one] using (hasDerivAt_pow 2 u₀).sub_const b
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ 2 - b) u₀ := hquad.continuousAt
  have hψ : HasDerivAt (fun u : ℝ ↦ |u ^ 2 - b|) c u₀ := by
    rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
    · have hc : c = -(2 * u₀) := by
        simp [c, _root_.sign_neg hneg]
      rw [hc]
      refine hquad.neg.congr_of_eventuallyEq ?_
      filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with u hu
      exact abs_of_neg hu
    · have hc : c = 2 * u₀ := by
        simp [c, _root_.sign_pos hpos]
      rw [hc]
      refine hquad.congr_of_eventuallyEq ?_
      filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with u hu
      exact abs_of_pos hu
  have hcomp : HasFDerivAt (fun z : H ↦ |(L z) ^ 2 - b|) (c • L) x :=
    hψ.comp_hasFDerivAt x L.hasFDerivAt
  have hfun : (fun z : H ↦ |(L z) ^ 2 - b|) = phaseRetrievalLoss a b := by
    ext z
    simp [L, phaseRetrievalLoss_def]
  have hdual : c • L = InnerProductSpace.toDual ℝ H (phaseRetrievalGrad a b x) := by
    rw [phaseRetrievalGrad_def, ← hu₀_eq, ← map_smul]
  rw [hasGradientAt_iff_hasFDerivAt, ← hfun, ← hdual]
  exact hcomp

/-- At any point on the quadratic kink set `⟪a, x⟫_ℝ ^ 2 = b`, `phaseRetrievalGrad a b x` equals `0`
and belongs to `hilbertSubdiff (phaseRetrievalLoss a b) x` (global minimizer of `|⟪a, ·⟫^2 - b|`).
-/
theorem phaseRetrievalGrad_mem_hilbertSubdiff_of_sq_eq
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : H) {b : ℝ} {x : H} (hx : ⟪a, x⟫_ℝ ^ 2 = b) :
    phaseRetrievalGrad a b x ∈ hilbertSubdiff (phaseRetrievalLoss a b) x := by
  rw [phaseRetrievalGrad_def, hx, sub_self, _root_.sign_zero, SignType.coe_zero, mul_zero,
    zero_smul, mem_hilbertSubdiff_iff]
  intro y
  rw [phaseRetrievalLoss_def, hx, sub_self, abs_zero, inner_zero_left, add_zero]
  exact phaseRetrievalLoss_nonneg a b y

/-- For nonzero sensing vector `a ≠ 0` and strictly positive measurement `0 < b`,
`phaseRetrievalLoss a b` is not Fréchet differentiable at any kink point `x` satisfying
`⟪a, x⟫_ℝ ^ 2 = b` (when `b = 0`, the loss `⟪a, x⟫_ℝ ^ 2` is smooth everywhere). -/
theorem not_differentiableAt_phaseRetrievalLoss_of_sq_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : H} {b : ℝ} {x : H} (ha : a ≠ 0) (hb : 0 < b) (hx : ⟪a, x⟫_ℝ ^ 2 = b) :
    ¬ DifferentiableAt ℝ (phaseRetrievalLoss a b) x := by
  intro hd
  have hax_ne : ⟪a, x⟫_ℝ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hx; linarith
  have ha_norm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  set v : H := (2 * ⟪a, x⟫_ℝ * ‖a‖ ^ 2)⁻¹ • a
  have hv_inner : 2 * ⟪a, x⟫_ℝ * ⟪a, v⟫_ℝ = 1 := by
    simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hax_ne, ha_norm]
  let γ : ℝ → H := fun t ↦ x + t • v
  have hγ_deriv : HasDerivAt γ v 0 := by
    dsimp only [γ]
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hcomp_diff : DifferentiableAt ℝ (phaseRetrievalLoss a b ∘ γ) 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt hγ_deriv (by simp [γ])).differentiableAt
  set c : ℝ := ⟪a, v⟫_ℝ ^ 2
  have hquad : ∀ t : ℝ, ⟪a, γ t⟫_ℝ ^ 2 - b = t + c * t ^ 2 := fun t ↦ by
    simp only [γ, inner_add_right, real_inner_smul_right]
    calc (⟪a, x⟫_ℝ + t * ⟪a, v⟫_ℝ) ^ 2 - b
        = (⟪a, x⟫_ℝ ^ 2 - b) + t * (2 * ⟪a, x⟫_ℝ * ⟪a, v⟫_ℝ) + c * t ^ 2 := by
          dsimp only [c]; ring
      _ = t + c * t ^ 2 := by rw [hx, sub_self, zero_add, hv_inner, mul_one]
  have hpoly_deriv : HasDerivAt (fun t : ℝ ↦ t + c * t ^ 2) 1 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c
    simpa using hid.fun_add hsq
  set δ : ℝ := (|c| + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hfactor_pos : ∀ t ∈ Set.Ioo (-δ) δ, 0 < 1 + c * t := fun t ht ↦ by
    have hct_le : |c * t| ≤ |c| * δ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg c)
    have hcδ : |c| * δ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    linarith [(abs_lt.mp (lt_of_le_of_lt hct_le hcδ)).1]
  have hnhds_pos :
      ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, (phaseRetrievalLoss a b ∘ γ) t = t + c * t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos)] with t ht0 htb
    have hnn : 0 ≤ t + c * t ^ 2 := by
      rw [show t + c * t ^ 2 = t * (1 + c * t) by ring]
      exact mul_nonneg ht0 (hfactor_pos t htb).le
    simp only [Function.comp_apply, phaseRetrievalLoss_def, hquad t, abs_of_nonneg hnn]
  have hnhds_neg :
      ∀ᶠ t in 𝓝[Set.Iic (0 : ℝ)] 0, (phaseRetrievalLoss a b ∘ γ) t = -(t + c * t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos)] with t ht0 htb
    have hnp : t + c * t ^ 2 ≤ 0 := by
      rw [show t + c * t ^ 2 = t * (1 + c * t) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg ht0 (hfactor_pos t htb).le
    simp only [Function.comp_apply, phaseRetrievalLoss_def, hquad t, abs_of_nonpos hnp]
  have h0_eq : phaseRetrievalLoss a b (γ 0) = 0 := by
    simp [phaseRetrievalLoss_def, hquad 0]
  have hpos : HasDerivWithinAt (phaseRetrievalLoss a b ∘ γ) 1 (Set.Ici 0) 0 :=
    hpoly_deriv.hasDerivWithinAt.congr_of_eventuallyEq hnhds_pos (by dsimp; rw [h0_eq]; ring)
  have hneg : HasDerivWithinAt (phaseRetrievalLoss a b ∘ γ) (-1) (Set.Iic 0) 0 :=
    hpoly_deriv.neg.hasDerivWithinAt.congr_of_eventuallyEq hnhds_neg (by dsimp; rw [h0_eq]; ring)
  have heq1 : deriv (phaseRetrievalLoss a b ∘ γ) 0 = 1 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Ici 0).eq Set.self_mem_Ici hcomp_diff.hasDerivAt.hasDerivWithinAt hpos)
  have heq2 : deriv (phaseRetrievalLoss a b ∘ γ) 0 = -1 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Iic 0).eq Set.self_mem_Iic hcomp_diff.hasDerivAt.hasDerivWithinAt hneg)
  linarith

end PhaseRetrievalCalculus

end Papers.arxiv_2512_02342
