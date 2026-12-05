module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kang Liu, Wei Peng, and Jianchen Hu, "Learning
based convex approximation for constrained parametric optimization", arXiv:2505.04037 (v1),
https://arxiv.org/abs/2505.04037v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_04037.ReluKktAndMainConvergence
public import Papers.arxiv_2505_04037.StabilityAndEffectiveness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Parametrized Correction Calculus, Berge Program Bridge, and 2D/ACOPF Benchmarks

Completes the parametrized equality-correction chain-rule calculus, the direct Berge Maximum Theorem
bridge for `ParametricConstrainedProgram`, and concrete 2D and AC Optimal Power Flow (ACOPF)
benchmark witnesses for Kang Liu, Wei Peng, and Jianchen Hu, *"Learning based convex approximation
for constrained parametric optimization"* (`arXiv:2505.04037v1`):

1. **Parametrized Equality-Correction Chain Rule & Stationarity**: Fréchet derivative and gradient
   formulas (`fderiv_paramIneqViolation`, `gradient_paramIneqViolation`) and fixed-point feasibility
   preservation of `paramCorrectionStep` and `paramCorrectionLifted`.
2. **Direct Berge Program Bridge & UHC-Only Sharpness**: correspondence bridges, topological fiber
   compactness and `UpperHemicontinuous P.feasibleSet` without metrizability
   (`isCompact_and_upperHemicontinuous_feasibleSet`), Berge specialization
   (`berge_optValue_continuous_and_solutionSet_upperHemicontinuous`), and smooth 1D counterexample
   `uhcOnly1DProgram` (`counterexample_uhc_only_not_uhc_solutionSet`).
3. **Concrete 2D Joint Non-Vacuity Witness (`twoDimConstrainedQP`)**: 2D parametric QP with active
   inequality ($\mu^* = 1/2 > 0$) and active equality ($\lambda^*(1/4) = -1/4 \ne 0$) constraints
   jointly inhabiting `icnn_alm_converges_to_kkt_classical` with strictly positive decaying inner
   tolerances `0 < ε k` via `pointInfNormFicnn`.
4. **Non-Degenerate 2-Bus, 1-Line ACOPF Instantiation (`twoBusAcopfNetwork`)**: 8-variable,
   13-inequality, 4-equality Kirchhoff power-flow benchmark satisfying `HasCompactFeasible` and
   `HasSmoothFunctions` at `twoBusLoad`.

## Main declarations

- `joinEuclideanCLM`, `ParametricConstrainedProgram.fderiv_paramIneqViolation`,
  `ParametricConstrainedProgram.gradient_paramIneqViolation`,
  `ParametricConstrainedProgram.paramCorrectionStep_eq_self_of_ineq_nonpos`,
  `ParametricConstrainedProgram.iter_paramCorrectionStep_eq_self_of_ineq_nonpos`,
  `ParametricConstrainedProgram.paramCorrectionLifted_isFeasible_of_isFeasible`.
- `ParametricConstrainedProgram.optValue_eq_correspondenceInf`,
  `ParametricConstrainedProgram.solutionSet_eq_argminCorrespondence`,
  `ParametricConstrainedProgram.isCompact_and_upperHemicontinuous_feasibleSet`,
  `ParametricConstrainedProgram.isContinuousCorrespondence_feasibleSet`,
  `ParametricConstrainedProgram.berge_optValue_continuous_and_solutionSet_upperHemicontinuous`,
  `uhcOnly1DProgram`, `counterexample_uhc_only_not_uhc_solutionSet`.
- `twoDimConstrainedQP`, `twoDimOptPrimal`, `twoDimOptMu`, `twoDimOptLam`,
  `hasCompactFeasible_twoDimConstrainedQP`, `hasSmoothFunctions_twoDimConstrainedQP`,
  `hasLICQOnFeasible_twoDimConstrainedQP`, `hasMFCQOnFeasible_twoDimConstrainedQP`,
  `domain_mem_nhds_twoDimOptPrimal`, `solutionSet_twoDimConstrainedQP`,
  `isKKTPoint_twoDimConstrainedQP`, `twoDimConstrainedQP_inexact_alm_joint_witness`.
- `twoBusAcopfNetwork`, `twoBusLoad`, `twoBusFlatDispatch`,
  `hasCompactFeasible_twoBusAcopfNetwork`, `hasSmoothFunctions_twoBusAcopfNetwork`.

## Source correspondence

Formalizes compiled material from `arXiv:2505.04037v1` (`neurips_2025.tex`):
- Section 4.3.1 (`\label{sec:correction_implicit_balanced}`, lines 312–326) & Section 4.3.3
  (`\label{sec:correction_iter_balanced}`, lines 340–346): `joinEuclideanCLM` and
  `ParametricConstrainedProgram` correction-calculus theorems.
- Section 5.2 (line 393) & Appendix A.2, Theorem A.8 (`\label{thm:berge_corollary_app}`,
  lines 760–808): Berge continuity bridge, `uhcOnly1DProgram`, and
  `counterexample_uhc_only_not_uhc_solutionSet`.
- Section 5.1 & Appendix A.1.2:
  `twoDimConstrainedQP` and `twoDimConstrainedQP_inexact_alm_joint_witness`.
- Section 6.1 & Appendix B.2 (`\label{subsec:acopf_model}`,
  lines 979–1023): `twoBusAcopfNetwork`, `twoBusLoad`, `twoBusFlatDispatch`,
  `hasCompactFeasible_twoBusAcopfNetwork`, and `hasSmoothFunctions_twoBusAcopfNetwork`.

## Formalization Notes

- **Section 5.2 (line 393) vs. Appendix A.2, Theorem A.8 (`\label{thm:berge_corollary_app}`,
  line 770) — upper hemicontinuity vs. full correspondence continuity of $Y(x)$**: Section 5.2
  (line 393) states optimal-solution stability under upper semicontinuity of $Y(x)$, whereas
  Theorem A.8 (line 770, with its parenthetical note) requires $Y(x)$ to be both upper and lower
  semicontinuous. Compact `P.domain` and jointly continuous constraints yield compact fibers and
  `UpperHemicontinuous P.feasibleSet`, while `counterexample_uhc_only_not_uhc_solutionSet` confirms
  that omitting `LowerHemicontinuous P.feasibleSet` breaks continuity of `P.optValue` and upper
  hemicontinuity of `P.solutionSet`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2505_04037

open Optimization

/-! ### 1. Chain-Rule Calculus and Stationarity for Parametrized Equality Correction -/

section ParamCorrectionCalculus

/-- Continuous linear concatenation `(z, w) ↦ joinEuclidean z w` into
`EuclideanSpace ℝ (Fin (nInd + q))`. -/
noncomputable def joinEuclideanCLM (nInd q : ℕ) :
    EuclideanSpace ℝ (Fin nInd) × EuclideanSpace ℝ (Fin q) →L[ℝ]
      EuclideanSpace ℝ (Fin (nInd + q)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ joinEuclidean p.1 p.2
      map_add' := fun _ _ ↦ by
        ext k; exact Fin.addCases (fun _ ↦ by simp [joinEuclidean_castAdd])
          (fun _ ↦ by simp [joinEuclidean_natAdd]) k
      map_smul' := fun _ _ ↦ by
        ext k; exact Fin.addCases (fun _ ↦ by simp [joinEuclidean_castAdd])
          (fun _ ↦ by simp [joinEuclidean_natAdd]) k }
theorem joinEuclideanCLM_def (nInd q : ℕ) (z : EuclideanSpace ℝ (Fin nInd))
    (w : EuclideanSpace ℝ (Fin q)) : joinEuclideanCLM nInd q (z, w) = joinEuclidean z w := rfl
@[simp, grind =] theorem joinEuclideanCLM_apply (nInd q : ℕ)
    (p : EuclideanSpace ℝ (Fin nInd) × EuclideanSpace ℝ (Fin q)) :
    joinEuclideanCLM nInd q p = joinEuclidean p.1 p.2 := rfl

namespace ParametricConstrainedProgram

variable {X : Type*} {nInd p q : ℕ} (P : ParametricConstrainedProgram X (nInd + q) p q)
  {x : X} {φ : X → EuclideanSpace ℝ (Fin nInd) → EuclideanSpace ℝ (Fin q)}

private lemma hasFDerivAt_paramIneqViolation (hsmooth : P.HasSmoothFunctions x)
    (hφ : ContDiff ℝ 1 (φ x)) (z : EuclideanSpace ℝ (Fin nInd)) :
    HasFDerivAt (P.paramIneqViolation x φ)
      (∑ j : Fin p, Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j) •
        ((fderiv ℝ (fun y ↦ P.ineqCon x y j) (joinEuclidean z (φ x z))).comp
          ((joinEuclideanCLM nInd q).comp
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin nInd))).prod
              (fderiv ℝ (φ x) z))))) z := by
  let Jz := (joinEuclideanCLM nInd q).comp
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin nInd))).prod (fderiv ℝ (φ x) z))
  have heq : P.paramIneqViolation x φ = fun z' ↦ ∑ j : Fin p,
      (1 / 2 : ℝ) * (Real.relu (P.ineqCon x (joinEuclidean z' (φ x z')) j)) ^ 2 := by
    funext z'; rw [P.paramIneqViolation_apply, Finset.mul_sum]
  rw [heq]
  have hlift : HasFDerivAt (fun z' ↦ joinEuclidean z' (φ x z')) Jz z :=
    (joinEuclideanCLM nInd q).hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk ((hφ.differentiable one_ne_zero z).hasFDerivAt))
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hgj : HasFDerivAt
      ((fun y ↦ P.ineqCon x y j) ∘ fun z' ↦ joinEuclidean z' (φ x z'))
      ((fderiv ℝ (fun y ↦ P.ineqCon x y j) (joinEuclidean z (φ x z))).comp Jz) z :=
    HasFDerivAt.comp z
      (((hsmooth.2.1 j).differentiable one_ne_zero (joinEuclidean z (φ x z))).hasFDerivAt) hlift
  have hcomp : HasFDerivAt
      ((fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.relu t) ^ 2) ∘
        fun z' ↦ P.ineqCon x (joinEuclidean z' (φ x z')) j)
      (Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j) •
        ((fderiv ℝ (fun y ↦ P.ineqCon x y j) (joinEuclidean z (φ x z))).comp Jz)) z :=
    (hasDerivAt_half_relu_sq (P.ineqCon x (joinEuclidean z (φ x z)) j)).comp_hasFDerivAt z hgj
  exact hcomp

/-- **Chain-rule Fréchet derivative of `P.paramIneqViolation`**: lifts `(dz, fderiv ℝ (φ x) z dz)`
via `joinEuclidean` and pairs with ReLU-weighted inequality constraint derivatives. -/
theorem fderiv_paramIneqViolation (hsmooth : P.HasSmoothFunctions x) (hφ : ContDiff ℝ 1 (φ x))
    (z dz : EuclideanSpace ℝ (Fin nInd)) :
    fderiv ℝ (P.paramIneqViolation x φ) z dz =
      ∑ j, Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j) *
        fderiv ℝ (fun y ↦ P.ineqCon x y j) (joinEuclidean z (φ x z))
          (joinEuclidean dz (fderiv ℝ (φ x) z dz)) := by
  rw [(P.hasFDerivAt_paramIneqViolation hsmooth hφ z).fderiv]; simp [smul_eq_mul]

/-- **Chain-rule gradient of `P.paramIneqViolation`**: ReLU-weighted sum of Riesz vectors of
$dz \mapsto D g_{x,j}(z, \varphi_x(z))(dz, D\varphi_x(z)\,dz)$. -/
theorem gradient_paramIneqViolation (hsmooth : P.HasSmoothFunctions x) (hφ : ContDiff ℝ 1 (φ x))
    (z : EuclideanSpace ℝ (Fin nInd)) :
    ∇ (P.paramIneqViolation x φ) z =
      ∑ j, Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nInd))).symm
          ((fderiv ℝ (fun y ↦ P.ineqCon x y j) (joinEuclidean z (φ x z))).comp
            ((joinEuclideanCLM nInd q).comp
              ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin nInd))).prod
                (fderiv ℝ (φ x) z)))) := by
  let Jz := (joinEuclideanCLM nInd q).comp
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin nInd))).prod (fderiv ℝ (φ x) z))
  let v := ∑ j, Real.relu (P.ineqCon x (joinEuclidean z (φ x z)) j) •
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nInd))).symm
      ((fderiv ℝ (fun y ↦ P.ineqCon x y j) (joinEuclidean z (φ x z))).comp Jz)
  have hfd : HasFDerivAt (P.paramIneqViolation x φ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nInd)) v) z := by
    dsimp only [v, Jz]; rw [map_sum]
    simpa only [map_smul, LinearIsometryEquiv.apply_symm_apply] using
      P.hasFDerivAt_paramIneqViolation hsmooth hφ z
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- When all inequality constraints are nonpositive at `joinEuclidean z (φ x z)`, the gradient
`∇ (P.paramIneqViolation x φ) z` vanishes and `P.paramCorrectionStep x φ γ` leaves `z` fixed. -/
theorem paramCorrectionStep_eq_self_of_ineq_nonpos (γ : ℝ) (hsmooth : P.HasSmoothFunctions x)
    (hφ : ContDiff ℝ 1 (φ x)) {z : EuclideanSpace ℝ (Fin nInd)}
    (hineq : ∀ j, P.ineqCon x (joinEuclidean z (φ x z)) j ≤ 0) :
    ∇ (P.paramIneqViolation x φ) z = 0 ∧ P.paramCorrectionStep x φ γ z = z := by
  have hgrad : ∇ (P.paramIneqViolation x φ) z = 0 := by
    rw [P.gradient_paramIneqViolation hsmooth hφ z]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Real.relu_of_nonpos (hineq j), zero_smul]
  exact ⟨hgrad, by rw [P.paramCorrectionStep_def, hgrad, smul_zero, sub_zero]⟩

/-- Any `T`-fold iterate `(P.paramCorrectionStep x φ γ)^[T] z` remains fixed at `z` whenever all
inequality constraints are nonpositive at `joinEuclidean z (φ x z)`. -/
theorem iter_paramCorrectionStep_eq_self_of_ineq_nonpos (γ : ℝ) (T : ℕ)
    (hsmooth : P.HasSmoothFunctions x) (hφ : ContDiff ℝ 1 (φ x))
    {z : EuclideanSpace ℝ (Fin nInd)}
    (hineq : ∀ j, P.ineqCon x (joinEuclidean z (φ x z)) j ≤ 0) :
    (P.paramCorrectionStep x φ γ)^[T] z = z := by
  induction T with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', ih,
      (P.paramCorrectionStep_eq_self_of_ineq_nonpos γ hsmooth hφ hineq).2]

/-- If `joinEuclidean z (φ x z)` is feasible for `P`, `P.paramCorrectionLifted x φ γ z` equals
`joinEuclidean z (φ x z)` and remains feasible for `P`. -/
theorem paramCorrectionLifted_isFeasible_of_isFeasible (γ : ℝ) (hsmooth : P.HasSmoothFunctions x)
    (hφ : ContDiff ℝ 1 (φ x)) {z : EuclideanSpace ℝ (Fin nInd)}
    (hy : P.IsFeasible x (joinEuclidean z (φ x z))) :
    P.paramCorrectionLifted x φ γ z = joinEuclidean z (φ x z) ∧
      P.IsFeasible x (P.paramCorrectionLifted x φ γ z) := by
  have hlift : P.paramCorrectionLifted x φ γ z = joinEuclidean z (φ x z) := by
    rw [P.paramCorrectionLifted_def,
      (P.paramCorrectionStep_eq_self_of_ineq_nonpos γ hsmooth hφ hy.2.1).2]
  exact ⟨hlift, hlift ▸ hy⟩

end ParametricConstrainedProgram
end ParamCorrectionCalculus

/-! ### 2. Direct Berge Continuity Bridge and Upper-Hemicontinuity-Only Sharpness -/

section BergeProgramBridge
namespace ParametricConstrainedProgram

section GeneralX
variable {X : Type*} {n p q : ℕ} (P : ParametricConstrainedProgram X n p q)

private lemma isCompact_feasibleSet_of_continuousOn {x : X} (hdom : IsCompact P.domain)
    (hg : ∀ j, ContinuousOn (fun y ↦ P.ineqCon x y j) P.domain)
    (hh : ∀ i, ContinuousOn (fun y ↦ P.eqCon x y i) P.domain) : IsCompact (P.feasibleSet x) := by
  have : CompactSpace ↥P.domain := isCompact_iff_compactSpace.mp hdom
  have hcl1 : IsClosed {y : ↥P.domain | ∀ j, P.ineqCon x y.1 j ≤ 0} := by
    simpa only [Set.ofPred_forall, Function.comp_apply] using isClosed_iInter fun j ↦
      isClosed_le ((hg j).comp_continuous continuous_subtype_val Subtype.prop) continuous_const
  have hcl2 : IsClosed {y : ↥P.domain | ∀ i, P.eqCon x y.1 i = 0} := by
    simpa only [Set.ofPred_forall, Function.comp_apply] using isClosed_iInter fun i ↦
      isClosed_eq ((hh i).comp_continuous continuous_subtype_val Subtype.prop) continuous_const
  have himg : Subtype.val '' ({y : ↥P.domain | ∀ j, P.ineqCon x y.1 j ≤ 0} ∩
      {y : ↥P.domain | ∀ i, P.eqCon x y.1 i = 0}) = P.feasibleSet x := by
    ext y; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, Subtype.exists,
      P.mem_feasibleSet_iff, P.isFeasible_iff]
    exact ⟨by rintro ⟨_, hy, h, rfl⟩; exact ⟨hy, h⟩, fun ⟨hy, h⟩ ↦ ⟨y, hy, h, rfl⟩⟩
  exact himg ▸ (hcl1.inter hcl2).isCompact.image continuous_subtype_val

/-- Identification of `P.optValue` with `correspondenceInf P.feasibleSet P.obj`. -/
theorem optValue_eq_correspondenceInf (x : X) :
    P.optValue x = correspondenceInf P.feasibleSet P.obj x := by
  rw [P.optValue_def, correspondenceInf_apply]

/-- Identification of `P.solutionSet` with `argminCorrespondence P.feasibleSet P.obj`. -/
theorem solutionSet_eq_argminCorrespondence (x : X) :
    P.solutionSet x = argminCorrespondence P.feasibleSet P.obj x := by
  rw [P.solutionSet_def, argminCorrespondence_def]
end GeneralX

section TopologicalX
variable {X : Type*} [TopologicalSpace X] {n p q : ℕ} (P : ParametricConstrainedProgram X n p q)

private lemma exists_nhds_prod_of_continuousOn {D : Set (EuclideanSpace ℝ (Fin n))}
    {g : X × EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (Set.univ ×ˢ D))
    {x₀ : X} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ D) {W : Set ℝ} (hW : W ∈ 𝓝 (g (x₀, y))) :
    ∃ (Vx : Set X) (Wy : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Vx ∧ x₀ ∈ Vx ∧ IsOpen Wy ∧ y ∈ Wy ∧
        ∀ x' ∈ Vx, ∀ y' ∈ D, y' ∈ Wy → g (x', y') ∈ W := by
  obtain ⟨O, hO, hO_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hg (x₀, y) ⟨mem_univ x₀, hy⟩ hW)
  obtain ⟨Vx, Wy, hVx, hx₀, hWy, hyWy, hprod⟩ := mem_nhds_prod_iff'.mp hO
  exact ⟨Vx, Wy, hVx, hx₀, hWy, hyWy, fun x' hx' y' hy'D hy'Wy ↦
    mem_preimage.mp (hO_sub ⟨hprod ⟨hx', hy'Wy⟩, ⟨mem_univ x', hy'D⟩⟩)⟩

/-- **Topological compactness and upper hemicontinuity of `P.feasibleSet`**: if `P.domain` is
compact and every coordinate of `P.ineqCon` and `P.eqCon` is jointly continuous on
`Set.univ ×ˢ P.domain`, then every feasible fiber `P.feasibleSet x` is compact and `P.feasibleSet`
is upper hemicontinuous on `X` (requiring no metrizability on `X`). -/
theorem isCompact_and_upperHemicontinuous_feasibleSet (hdom : IsCompact P.domain)
    (hg : ∀ j, ContinuousOn (fun r : X × EuclideanSpace ℝ (Fin n) ↦ P.ineqCon r.1 r.2 j)
      (Set.univ ×ˢ P.domain))
    (hh : ∀ i, ContinuousOn (fun r : X × EuclideanSpace ℝ (Fin n) ↦ P.eqCon r.1 r.2 i)
      (Set.univ ×ˢ P.domain)) :
    (∀ x, IsCompact (P.feasibleSet x)) ∧ UpperHemicontinuous P.feasibleSet := by
  have hcomp_fib : ∀ x, IsCompact (P.feasibleSet x) := fun x ↦
    P.isCompact_feasibleSet_of_continuousOn hdom
      (fun j ↦ (hg j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hy ↦ ⟨mem_univ x, hy⟩)
      (fun i ↦ (hh i).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hy ↦ ⟨mem_univ x, hy⟩)
  refine ⟨hcomp_fib, UpperHemicontinuous.of_forall_isOpen fun x₀ U hU hsub ↦ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := P.domain \ U
  have hK : IsCompact K := hdom.inter_right hU.isClosed_compl
  have hsep : ∀ y : EuclideanSpace ℝ (Fin n),
      ∃ (Vx : Set X) (Wy : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen Vx ∧ x₀ ∈ Vx ∧ IsOpen Wy ∧
          (y ∈ K → y ∈ Wy ∧ ∀ x' ∈ Vx, ∀ y' ∈ P.feasibleSet x', y' ∉ Wy) := fun y ↦ by
    by_cases hyK : y ∈ K
    · have hy_nf : ¬ P.IsFeasible x₀ y := fun hf ↦ hyK.2 (hsub ((P.mem_feasibleSet_iff x₀).mpr hf))
      rw [P.isFeasible_iff] at hy_nf
      have hviol : (∃ j, 0 < P.ineqCon x₀ y j) ∨ (∃ i, P.eqCon x₀ y i ≠ 0) := by
        by_contra hno; push Not at hno; exact hy_nf ⟨hyK.1, hno.1, hno.2⟩
      rcases hviol with ⟨j, hj⟩ | ⟨i, hi⟩
      · obtain ⟨Vx, Wy, hVx, hx₀, hWy, hyWy, hloc⟩ :=
          exists_nhds_prod_of_continuousOn (hg j) hyK.1 (isOpen_Ioi.mem_nhds hj)
        exact ⟨Vx, Wy, hVx, hx₀, hWy, fun _ ↦ ⟨hyWy, fun x' hx' y' hy' hy'Wy ↦ by
          have hy'F := (P.mem_feasibleSet_iff x').mp hy'
          linarith [mem_Ioi.mp (hloc x' hx' y' hy'F.1 hy'Wy), hy'F.2.1 j]⟩⟩
      · obtain ⟨Vx, Wy, hVx, hx₀, hWy, hyWy, hloc⟩ :=
          exists_nhds_prod_of_continuousOn (hh i) hyK.1 (isOpen_compl_singleton.mem_nhds hi)
        exact ⟨Vx, Wy, hVx, hx₀, hWy, fun _ ↦ ⟨hyWy, fun x' hx' y' hy' hy'Wy ↦ by
          have hy'F := (P.mem_feasibleSet_iff x').mp hy'
          exact mem_compl_singleton_iff.mp (hloc x' hx' y' hy'F.1 hy'Wy) (hy'F.2.2 i)⟩⟩
    · exact ⟨univ, univ, isOpen_univ, mem_univ x₀, isOpen_univ, fun h ↦ (hyK h).elim⟩
  choose Vx Wy hVx_open hx₀Vx hWy_open hdisj using hsep
  obtain ⟨s, hs_sub, hs_fin, hs_cover⟩ := hK.elim_finite_subcover_image
    (fun y _ ↦ hWy_open y) (fun y hy ↦ mem_biUnion hy (hdisj y hy).1)
  filter_upwards [(biInter_mem hs_fin).mpr fun y _ ↦ (hVx_open y).mem_nhds (hx₀Vx y)] with
    x' hx' y' hy'
  by_contra hy'U
  obtain ⟨y, hys, hy'Wy⟩ := mem_iUnion₂.mp (hs_cover ⟨P.feasibleSet_subset_domain x' hy', hy'U⟩)
  exact (hdisj y (hs_sub hys)).2 x' (mem_iInter₂.mp hx' y hys) y' hy' hy'Wy

/-- Sufficient constraint-level criterion for `MeasureTheory.IsContinuousCorrespondence
P.feasibleSet`. -/
theorem isContinuousCorrespondence_feasibleSet (hdom : IsCompact P.domain)
    (hne : ∀ x, (P.feasibleSet x).Nonempty) (hlhc : LowerHemicontinuous P.feasibleSet)
    (hg : ∀ j, ContinuousOn (fun r : X × EuclideanSpace ℝ (Fin n) ↦ P.ineqCon r.1 r.2 j)
      (Set.univ ×ˢ P.domain))
    (hh : ∀ i, ContinuousOn (fun r : X × EuclideanSpace ℝ (Fin n) ↦ P.eqCon r.1 r.2 i)
      (Set.univ ×ˢ P.domain)) :
    MeasureTheory.IsContinuousCorrespondence P.feasibleSet := by
  obtain ⟨hcomp, huhc⟩ := P.isCompact_and_upperHemicontinuous_feasibleSet hdom hg hh
  exact MeasureTheory.isContinuousCorrespondence_iff.mpr ⟨hne, hcomp, huhc, hlhc⟩

/-- **Berge continuity and argmin upper hemicontinuity for `ParametricConstrainedProgram`**: when
`P.feasibleSet` is a continuous correspondence and `Function.uncurry P.obj` is continuous on
`SetValuedMap.graph P.feasibleSet`, every `P.solutionSet x` is nonempty and compact, `P.optValue`
is continuous on `X`, and `P.solutionSet` is upper hemicontinuous on `X`. -/
theorem berge_optValue_continuous_and_solutionSet_upperHemicontinuous
    (hY : MeasureTheory.IsContinuousCorrespondence P.feasibleSet)
    (hf : ContinuousOn (Function.uncurry P.obj) (SetValuedMap.graph P.feasibleSet)) :
    (∀ x, (P.solutionSet x).Nonempty ∧ IsCompact (P.solutionSet x)) ∧
      Continuous P.optValue ∧ UpperHemicontinuous P.solutionSet := by
  rw [funext P.optValue_eq_correspondenceInf, funext P.solutionSet_eq_argminCorrespondence]
  exact berge_min_continuous_and_upperHemicontinuous_of_continuousOn_graph hY hf
end TopologicalX

end ParametricConstrainedProgram

/-- Smooth 1D parametric program on $\mathcal{Y} = [0, 2]$ minimizing $y_0$ subject to
$y_0 (1 - y_0) + x^2 / (1 + x^2) \le 0$, satisfying all standing regularity assumptions
(`HasCompactFeasible`, `HasSmoothFunctions`, `HasLICQOnFeasible`, and `HasMFCQOnFeasible`) for
every $x \in \mathbb{R}$, while witnessing failure of value continuity and solution upper
hemicontinuity when `feasibleSet` is upper hemicontinuous without being lower hemicontinuity. -/
noncomputable def uhcOnly1DProgram : ParametricConstrainedProgram ℝ 1 1 0 where
  domain := {y | y 0 ∈ Set.Icc (0 : ℝ) 2}
  obj := fun _ y ↦ y 0
  ineqCon := fun x y _ ↦ y 0 * (1 - y 0) + x ^ 2 / (1 + x ^ 2)
  eqCon := fun _ _ ↦ Fin.elim0

/-- Explicit unfolding of `uhcOnly1DProgram`. -/
theorem uhcOnly1DProgram_def :
    uhcOnly1DProgram =
      ⟨{y | y 0 ∈ Set.Icc (0 : ℝ) 2}, fun _ y ↦ y 0,
        fun x y _ ↦ y 0 * (1 - y 0) + x ^ 2 / (1 + x ^ 2), fun _ _ ↦ Fin.elim0⟩ := by rfl
@[simp, grind =] theorem uhcOnly1DProgram_domain :
    uhcOnly1DProgram.domain = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (0 : ℝ) 2} := by rfl
@[simp, grind =] theorem uhcOnly1DProgram_obj (x : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    uhcOnly1DProgram.obj x y = y 0 := by rfl
@[simp, grind =] theorem uhcOnly1DProgram_ineqCon (x : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (j : Fin 1) : uhcOnly1DProgram.ineqCon x y j = y 0 * (1 - y 0) + x ^ 2 / (1 + x ^ 2) := by
  rfl
@[simp, grind =] theorem uhcOnly1DProgram_eqCon (x : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (i : Fin 0) : uhcOnly1DProgram.eqCon x y i = i.elim0 := by rfl

private lemma one_lt_of_mem_feasibleSet_uhcOnly1DProgram {x : ℝ} (hx : x ≠ 0)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ uhcOnly1DProgram.feasibleSet x) : 1 < y 0 := by
  have hyF := (uhcOnly1DProgram.mem_feasibleSet_iff x).mp hy
  have hpos : 0 < x ^ 2 / (1 + x ^ 2) := div_pos (sq_pos_of_ne_zero hx) (by positivity)
  have hineq := hyF.2.1 0
  simp only [uhcOnly1DProgram_ineqCon] at hineq
  by_contra hle; push Not at hle
  have hnn : 0 ≤ y 0 * (1 - y 0) := mul_nonneg hyF.1.1 (sub_nonneg.mpr hle)
  linarith

private lemma exists_ne_zero_of_eventually_nhds_zero {P : ℝ → Prop}
    (hev : ∀ᶠ x in 𝓝 (0 : ℝ), P x) : ∃ x ≠ 0, P x := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r / 2, (half_pos hr_pos).ne', hr_sub ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hr_pos).le]; linarith

/-- **Sharpness of lower hemicontinuity in Berge's theorem**: `uhcOnly1DProgram` has compact
domain, nonempty compact feasible fibers, globally $C^1$ functions, `HasLICQOnFeasible` and
`HasMFCQOnFeasible` at every parameter $x \in \mathbb{R}$, jointly continuous objective and
constraints, and `UpperHemicontinuous uhcOnly1DProgram.feasibleSet`, yet fails lower hemicontinuity
of `feasibleSet`, continuity of `optValue` at `0`, and upper hemicontinuity of `solutionSet`. -/
theorem counterexample_uhc_only_not_uhc_solutionSet :
    IsCompact uhcOnly1DProgram.domain ∧
    (∀ x, uhcOnly1DProgram.HasCompactFeasible x) ∧
    (∀ x, uhcOnly1DProgram.HasSmoothFunctions x) ∧
    (∀ x, uhcOnly1DProgram.HasLICQOnFeasible x) ∧
    (∀ x, uhcOnly1DProgram.HasMFCQOnFeasible x) ∧
    Continuous (Function.uncurry uhcOnly1DProgram.obj) ∧
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ uhcOnly1DProgram.ineqCon p.1 p.2 0) ∧
    UpperHemicontinuous uhcOnly1DProgram.feasibleSet ∧
    ¬ LowerHemicontinuous uhcOnly1DProgram.feasibleSet ∧
    ¬ ContinuousAt uhcOnly1DProgram.optValue 0 ∧
    ¬ UpperHemicontinuous uhcOnly1DProgram.solutionSet := by
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let yTwo : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  have hdom : IsCompact uhcOnly1DProgram.domain := by
    have himg : (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc (0 : ℝ) 2 =
        uhcOnly1DProgram.domain := by
      ext y; simp only [mem_image, uhcOnly1DProgram_domain, mem_ofPred_eq]
      exact ⟨fun ⟨t, ht, hty⟩ ↦ hty ▸ ht, fun hy ↦ ⟨y 0, hy, by ext i; rw [Fin.eq_zero i]⟩⟩
    exact himg ▸ isCompact_Icc.image
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))
  have hcont_ineq :
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ uhcOnly1DProgram.ineqCon p.1 p.2 0) :=
    ((L0.continuous.comp continuous_snd).mul
        (continuous_const.sub (L0.continuous.comp continuous_snd))).add
      ((continuous_fst.pow 2).div (continuous_const.add (continuous_fst.pow 2))
        fun _ ↦ by positivity)
  obtain ⟨hcomp_fib, huhc_feas⟩ :=
    uhcOnly1DProgram.isCompact_and_upperHemicontinuous_feasibleSet hdom
      (fun j ↦ by rw [Fin.eq_zero j]; exact hcont_ineq.continuousOn) (fun i ↦ i.elim0)
  have hyTwo_mem : ∀ x, yTwo ∈ uhcOnly1DProgram.feasibleSet x := fun x ↦ by
    have hlt1 : x ^ 2 / (1 + x ^ 2) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    refine ⟨by simp [yTwo], fun _ ↦ ?_, fun i ↦ i.elim0⟩
    simp only [uhcOnly1DProgram_ineqCon, yTwo]
    linarith
  have hcomp_all : ∀ x, uhcOnly1DProgram.HasCompactFeasible x := fun x ↦
    ⟨hdom, ⟨yTwo, hyTwo_mem x⟩, hcomp_fib x⟩
  have hlicq_all : ∀ x, uhcOnly1DProgram.HasLICQOnFeasible x := fun x y _ ↦ by
    let Q := uhcOnly1DProgram.toNonlinearProgram x
    rw [Q.hasLICQ_iff_forall_sum_eq_zero y]
    intro ν lam hzero hsum
    refine ⟨funext fun i ↦ i.elim0, funext fun j ↦ ?_⟩
    rw [Fin.eq_zero j, Pi.zero_apply]
    by_cases hact : (0 : Fin 1) ∈ Q.activeSet y
    · have hg0 : y 0 * (1 - y 0) + x ^ 2 / (1 + x ^ 2) = 0 :=
        (uhcOnly1DProgram.mem_activeSet_toNonlinearProgram_iff x).mp hact
      have hderiv_ne : 1 - 2 * y 0 ≠ 0 := by
        intro h0
        have hdiv_nn : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
        nlinarith [sq_nonneg (1 - 2 * y 0)]
      have hfd_in : HasFDerivAt (Q.ineqCon 0) (-((1 - 2 * y 0) • L0)) y := by
        have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
            z 0 * (1 - z 0) + x ^ 2 / (1 + x ^ 2)) ((1 - 2 * y 0) • L0) y := by
          have hp := ((L0.hasFDerivAt (x := y)).mul
            ((hasFDerivAt_const (1 : ℝ) y).sub (L0.hasFDerivAt (x := y)))).add_const
            (x ^ 2 / (1 + x ^ 2))
          refine hp.congr_fderiv ?_
          ext v; simp [L0]; ring
        exact h1.neg
      have heval := DFunLike.congr_fun hsum (EuclideanSpace.single 0 1)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one,
        hfd_in.fderiv, smul_apply, neg_apply, smul_eq_mul, zero_apply, L0] at heval
      have hL1 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) = 1 := by
        simp
      rw [hL1, mul_one] at heval
      rcases mul_eq_zero.mp heval with hlam0 | hneg
      · exact hlam0
      · exact absurd (neg_eq_zero.mp hneg) hderiv_ne
    · exact hzero 0 hact
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 < (1 / 2 : ℝ)}
  have hU_open : IsOpen U := isOpen_Iio.preimage L0.continuous
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ uhcOnly1DProgram.feasibleSet 0 :=
    ⟨by simp, fun _ ↦ by norm_num, fun i ↦ i.elim0⟩
  have hnot_lhc : ¬ LowerHemicontinuous uhcOnly1DProgram.feasibleSet := fun hlhc ↦ by
    obtain ⟨x, hx, y, hyF, hyU⟩ := exists_ne_zero_of_eventually_nhds_zero
      ((lowerHemicontinuousAt_iff.mp (hlhc 0)) U hU_open ⟨0, h0_mem, by simp [U]⟩)
    have hgt := one_lt_of_mem_feasibleSet_uhcOnly1DProgram hx hyF
    change y 0 < 1 / 2 at hyU; linarith
  have hopt0 : uhcOnly1DProgram.optValue 0 = 0 := le_antisymm
    (by simpa using uhcOnly1DProgram.optValue_le_of_mem
          (uhcOnly1DProgram.bddBelow_obj_image_of_hasCompactFeasible (hcomp_all 0)
            L0.continuous.continuousOn) h0_mem)
    (uhcOnly1DProgram.le_optValue_of_forall_le ⟨0, h0_mem⟩ fun y hy ↦ hy.1.1)
  have hnot_cont : ¬ ContinuousAt uhcOnly1DProgram.optValue 0 := fun hcont ↦ by
    obtain ⟨x, hx, hlt⟩ := exists_ne_zero_of_eventually_nhds_zero
      (hcont.eventually (isOpen_Iio.mem_nhds (by rw [hopt0]; norm_num :
        uhcOnly1DProgram.optValue 0 < 1 / 2)))
    have hge1 : 1 ≤ uhcOnly1DProgram.optValue x :=
      uhcOnly1DProgram.le_optValue_of_forall_le ⟨yTwo, hyTwo_mem x⟩ fun y hy ↦
        (one_lt_of_mem_feasibleSet_uhcOnly1DProgram hx hy).le
    linarith
  have hnot_uhc_sol : ¬ UpperHemicontinuous uhcOnly1DProgram.solutionSet := fun huhc ↦ by
    have hsol0_sub : uhcOnly1DProgram.solutionSet 0 ⊆ U := fun y hy ↦ by
      have hle : y 0 ≤ 0 := isMinOn_iff.mp ((uhcOnly1DProgram.mem_solutionSet_iff 0).mp hy).2 0
        h0_mem
      change y 0 < 1 / 2; linarith
    obtain ⟨x, hx, hsub⟩ := exists_ne_zero_of_eventually_nhds_zero
      (huhc.forall_isOpen 0 U hU_open hsol0_sub)
    obtain ⟨ySol, hySol_feas, hySol_min⟩ :=
      (hcomp_fib x).exists_isMinOn ⟨yTwo, hyTwo_mem x⟩ L0.continuous.continuousOn
    have hySol_mem : ySol ∈ uhcOnly1DProgram.solutionSet x :=
      (uhcOnly1DProgram.mem_solutionSet_iff x).mpr ⟨hySol_feas, hySol_min⟩
    have hyU : ySol ∈ U := hsub hySol_mem
    have hgt := one_lt_of_mem_feasibleSet_uhcOnly1DProgram hx hySol_feas
    change ySol 0 < 1 / 2 at hyU; linarith
  exact ⟨hdom, hcomp_all,
    fun _ ↦ ⟨L0.contDiff,
      fun _ ↦ (L0.contDiff.mul (contDiff_const.sub L0.contDiff)).add contDiff_const,
      fun i ↦ i.elim0⟩,
    hlicq_all, fun x ↦ (hlicq_all x).hasMFCQOnFeasible,
    L0.continuous.comp continuous_snd, hcont_ineq, huhc_feas, hnot_lhc, hnot_cont, hnot_uhc_sol⟩

end BergeProgramBridge

/-! ### 3. Concrete 2D Joint Non-Vacuity Witness for Constrained Optimization & Inexact ALM -/

section TwoDimConstrainedWitness

private noncomputable abbrev projFin2 (r : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) r

/-- Concrete 2D parametric constrained quadratic program on $\mathcal{Y} = [-2, 2]^2$ minimizing
$\tfrac{1}{2}(y_0^2 + y_1^2) - y_0$ subject to $y_0 - \tfrac{1}{2} \le 0$ and $y_1 - x = 0$. -/
noncomputable def twoDimConstrainedQP : ParametricConstrainedProgram ℝ 2 1 1 where
  domain := {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ y 1 ∈ Set.Icc (-2 : ℝ) 2}
  obj := fun _ y ↦ (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) - y 0
  ineqCon := fun _ y _ ↦ y 0 - (1 / 2 : ℝ); eqCon := fun x y _ ↦ y 1 - x
@[simp, grind =] theorem twoDimConstrainedQP_domain :
    twoDimConstrainedQP.domain =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ y 1 ∈ Set.Icc (-2 : ℝ) 2} := rfl
@[simp, grind =] theorem twoDimConstrainedQP_obj (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    twoDimConstrainedQP.obj x y = (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) - y 0 := rfl
@[simp, grind =] theorem twoDimConstrainedQP_ineqCon (x : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (j : Fin 1) : twoDimConstrainedQP.ineqCon x y j = y 0 - (1 / 2 : ℝ) := rfl
@[simp, grind =] theorem twoDimConstrainedQP_eqCon (x : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 1) : twoDimConstrainedQP.eqCon x y i = y 1 - x := rfl

/-- Exact parametric primal solution $y^*(x) = (1/2, x)$ of `twoDimConstrainedQP`. -/
noncomputable def twoDimOptPrimal (x : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, x]
@[simp, grind =] theorem twoDimOptPrimal_zero (x : ℝ) : twoDimOptPrimal x 0 = 1 / 2 := rfl
@[simp, grind =] theorem twoDimOptPrimal_one (x : ℝ) : twoDimOptPrimal x 1 = x := rfl

/-- Strictly positive optimal inequality KKT multiplier $\mu^* = 1 / 2$ for `twoDimConstrainedQP`.
-/
noncomputable def twoDimOptMu : Fin 1 → ℝ := fun _ ↦ 1 / 2
@[simp, grind =] theorem twoDimOptMu_apply (j : Fin 1) : twoDimOptMu j = 1 / 2 := rfl

/-- Parametric optimal equality KKT multiplier $\lambda^*(x) = -x$ for `twoDimConstrainedQP`. -/
def twoDimOptLam (x : ℝ) : Fin 1 → ℝ := fun _ ↦ -x
@[simp, grind =] theorem twoDimOptLam_apply (x : ℝ) (i : Fin 1) : twoDimOptLam x i = -x := rfl

private lemma isCompact_twoDimConstrainedQP_domain : IsCompact twoDimConstrainedQP.domain := by
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2 : ℝ) 2
  have himg : (WithLp.toLp 2) '' box = twoDimConstrainedQP.domain := by
    ext y; rw [mem_image, twoDimConstrainedQP_domain, mem_ofPred_eq]
    refine ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ ⟨hv 0 (mem_univ 0), hv 1 (mem_univ 1)⟩,
      fun hy ↦ ⟨WithLp.ofLp y, Set.mem_pi.mpr fun i _ ↦ by fin_cases i; exacts [hy.1, hy.2], rfl⟩⟩
  exact himg ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))

private lemma mem_feasibleSet_twoDimOptPrimal {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    twoDimOptPrimal x ∈ twoDimConstrainedQP.feasibleSet x := by
  rw [ParametricConstrainedProgram.mem_feasibleSet_iff,
    ParametricConstrainedProgram.isFeasible_iff]
  refine ⟨?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
  rw [twoDimConstrainedQP_domain, mem_ofPred_eq, twoDimOptPrimal_zero, twoDimOptPrimal_one]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- `twoDimConstrainedQP` satisfies `HasCompactFeasible x` for every $x \in [-1, 1]$. -/
theorem hasCompactFeasible_twoDimConstrainedQP {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    twoDimConstrainedQP.HasCompactFeasible x := by
  obtain ⟨hcomp_fib, -⟩ :=
    twoDimConstrainedQP.isCompact_and_upperHemicontinuous_feasibleSet
      isCompact_twoDimConstrainedQP_domain
      (fun _ ↦ (((projFin2 0).continuous.comp continuous_snd).sub continuous_const).continuousOn)
      (fun _ ↦ (((projFin2 1).continuous.comp continuous_snd).sub continuous_fst).continuousOn)
  exact ⟨isCompact_twoDimConstrainedQP_domain,
    ⟨twoDimOptPrimal x, mem_feasibleSet_twoDimOptPrimal hx⟩, hcomp_fib x⟩

/-- `twoDimConstrainedQP` satisfies `HasSmoothFunctions x` for every $x \in \mathbb{R}$. -/
theorem hasSmoothFunctions_twoDimConstrainedQP (x : ℝ) :
    twoDimConstrainedQP.HasSmoothFunctions x :=
  ⟨(contDiff_const.mul (((projFin2 0).contDiff.pow 2).add ((projFin2 1).contDiff.pow 2))).sub
      (projFin2 0).contDiff,
    fun _ ↦ (projFin2 0).contDiff.sub contDiff_const,
    fun _ ↦ (projFin2 1).contDiff.sub contDiff_const⟩

/-- `twoDimConstrainedQP` satisfies `HasLICQOnFeasible x` for every $x \in \mathbb{R}$. -/
theorem hasLICQOnFeasible_twoDimConstrainedQP (x : ℝ) :
    twoDimConstrainedQP.HasLICQOnFeasible x := by
  intro y _
  let Q := twoDimConstrainedQP.toNonlinearProgram x
  rw [Q.hasLICQ_iff_forall_sum_eq_zero y]
  intro ν lam _ hsum
  have hfd_eq : fderiv ℝ (Q.eqCon 0) y = projFin2 1 :=
    (((projFin2 1).hasFDerivAt (x := y)).sub_const x).fderiv
  have hfd_ineq : fderiv ℝ (Q.ineqCon 0) y = -(projFin2 0) :=
    ((((projFin2 0).hasFDerivAt (x := y)).sub_const (1 / 2 : ℝ)).neg).fderiv
  have hν0 : ν 0 = 0 := by
    simpa [hfd_eq, hfd_ineq, projFin2] using DFunLike.congr_fun hsum (EuclideanSpace.single 1 1)
  have hlam0 : -lam 0 = 0 := by
    simpa [hfd_eq, hfd_ineq, projFin2] using DFunLike.congr_fun hsum (EuclideanSpace.single 0 1)
  exact ⟨funext fun i ↦ by rw [Fin.eq_zero i, Pi.zero_apply]; exact hν0,
    funext fun j ↦ by rw [Fin.eq_zero j, Pi.zero_apply]; linarith⟩

/-- `twoDimConstrainedQP` satisfies `HasMFCQOnFeasible x` for every $x \in \mathbb{R}$. -/
theorem hasMFCQOnFeasible_twoDimConstrainedQP (x : ℝ) :
    twoDimConstrainedQP.HasMFCQOnFeasible x :=
  (hasLICQOnFeasible_twoDimConstrainedQP x).hasMFCQOnFeasible

/-- For $x \in [-1, 1]$, `twoDimOptPrimal x` lies strictly in the interior of
`twoDimConstrainedQP.domain`. -/
theorem domain_mem_nhds_twoDimOptPrimal {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    twoDimConstrainedQP.domain ∈ 𝓝 (twoDimOptPrimal x) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Set.Ioo (-2 : ℝ) 2 ∧ y 1 ∈ Set.Ioo (-2 : ℝ) 2}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (projFin2 0).continuous).inter
      (isOpen_Ioo.preimage (projFin2 1).continuous)
  have hyU : twoDimOptPrimal x ∈ U := by
    dsimp only [U]; rw [mem_ofPred_eq, twoDimOptPrimal_zero, twoDimOptPrimal_one]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  exact Filter.mem_of_superset (hU_open.mem_nhds hyU) fun _ hy ↦
    ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩

private lemma twoDim_feasible_bounds {x : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ twoDimConstrainedQP.feasibleSet x) : y 0 ≤ 1 / 2 ∧ y 1 = x := by
  have hyF := (twoDimConstrainedQP.mem_feasibleSet_iff x).mp hy
  have h0 := hyF.2.1 0; have h1 := hyF.2.2 0
  rw [twoDimConstrainedQP_ineqCon] at h0; rw [twoDimConstrainedQP_eqCon] at h1
  exact ⟨by linarith, by linarith⟩

/-- For $x \in [-1, 1]$, the optimal solution set `twoDimConstrainedQP.solutionSet x` is the
singleton `{twoDimOptPrimal x}`. -/
theorem solutionSet_twoDimConstrainedQP {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    twoDimConstrainedQP.solutionSet x = {twoDimOptPrimal x} := by
  ext y; rw [ParametricConstrainedProgram.mem_solutionSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hy, hmin⟩ ↦ ?_, ?_⟩
  · obtain ⟨_, hy1_eq⟩ := twoDim_feasible_bounds hy
    have hopt_le := isMinOn_iff.mp hmin (twoDimOptPrimal x) (mem_feasibleSet_twoDimOptPrimal hx)
    rw [twoDimConstrainedQP_obj, twoDimConstrainedQP_obj, twoDimOptPrimal_zero,
      twoDimOptPrimal_one, hy1_eq] at hopt_le
    have hy0_eq : y 0 = 1 / 2 := by nlinarith [sq_nonneg (y 0 - 1 / 2)]
    ext i; fin_cases i; exacts [hy0_eq, hy1_eq]
  · rintro rfl
    refine ⟨mem_feasibleSet_twoDimOptPrimal hx, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    obtain ⟨hz0_le, hz1_eq⟩ := twoDim_feasible_bounds hz
    rw [twoDimConstrainedQP_obj, twoDimConstrainedQP_obj, twoDimOptPrimal_zero,
      twoDimOptPrimal_one, hz1_eq]
    nlinarith [sq_nonneg (z 0 - 1 / 2)]

private lemma gradient_coord_fin2 (r : Fin 2) (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r - c) y = EuclideanSpace.single r 1 := by
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r - c)
      (EuclideanSpace.single r 1) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((projFin2 r).hasFDerivAt (x := y)).sub_const c).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, projFin2]
  exact hgrad.gradient

private lemma gradient_obj_twoDimConstrainedQP (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ∇ (twoDimConstrainedQP.obj x) y =
      (y 0 - 1) • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (projFin2 0) y :=
    (projFin2 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (projFin2 1) y :=
    (projFin2 1).hasFDerivAt
  have htot : HasFDerivAt (twoDimConstrainedQP.obj x) _ y :=
    (((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)).sub h0
  have hgrad : HasGradientAt (twoDimConstrainedQP.obj x)
      ((y 0 - 1) • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1) y := by
    rw [hasGradientAt_iff_hasFDerivAt]; refine htot.congr_fderiv ?_; ext v
    suffices (2 : ℝ)⁻¹ * (2 * y 0 * v 0) + 2⁻¹ * (2 * y 1 * v 1) - v 0 =
        (y 0 - 1) * v 0 + y 1 * v 1 by
      simpa [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, projFin2]
        using this
    ring
  exact hgrad.gradient

/-- For $x \in [-1, 1]$, `(twoDimOptPrimal x, twoDimOptMu, twoDimOptLam x)` satisfies all four KKT
conditions of `twoDimConstrainedQP` at `x`. -/
theorem isKKTPoint_twoDimConstrainedQP {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    twoDimConstrainedQP.IsKKTPoint x (twoDimOptPrimal x) twoDimOptMu (twoDimOptLam x) := by
  rw [ParametricConstrainedProgram.isKKTPoint_iff]
  refine ⟨mem_feasibleSet_twoDimOptPrimal hx, fun _ ↦ by simp, fun _ ↦ by simp, ?_⟩
  rw [gradient_obj_twoDimConstrainedQP x (twoDimOptPrimal x)]
  simp only [Fin.sum_univ_one, twoDimConstrainedQP_ineqCon, twoDimConstrainedQP_eqCon,
    gradient_coord_fin2, twoDimOptPrimal_zero, twoDimOptPrimal_one, twoDimOptMu_apply,
    twoDimOptLam_apply]
  ext r; fin_cases r
  · suffices (2 : ℝ)⁻¹ - 1 + 2⁻¹ = 0 by simpa using this
    norm_num
  · simp

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
  have hone : ∀ u v : ℝ, max (0 : ℝ) u - max (0 : ℝ) v ≤ |u - v| := fun u v ↦
    sub_le_iff_le_add.mpr (max_le (add_nonneg (abs_nonneg _) (le_max_left 0 v))
      (by linarith [le_abs_self (u - v), le_max_right (0 : ℝ) v]))
  exact abs_sub_le_iff.mpr ⟨hone a b, abs_sub_comm a b ▸ hone b a⟩

private lemma grad_classicalAugLagrangian_twoDimConstrainedQP_coords (x : ℝ) {r : ℝ} (hr : 0 < r)
    (m l : Fin 1 → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ (twoDimConstrainedQP.classicalAugLagrangian x r m l) z 0 =
        (z 0 - 1) + max 0 (m 0 + r * (z 0 - 1 / 2)) ∧
      ∇ (twoDimConstrainedQP.classicalAugLagrangian x r m l) z 1 =
        z 1 + (l 0 + r * (z 1 - x)) := by
  rw [twoDimConstrainedQP.gradient_classicalAugLagrangian hr m l
    (hasSmoothFunctions_twoDimConstrainedQP x) z, gradient_obj_twoDimConstrainedQP]
  simp [gradient_coord_fin2]

private lemma lipschitzOnWith_grad_twoDimConstrainedQP (x : ℝ) {r : ℝ} (hr : 0 < r)
    (m l : Fin 1 → ℝ) :
    LipschitzOnWith (1 + r).toNNReal
      (fun z ↦ ∇ (twoDimConstrainedQP.classicalAugLagrangian x r m l) z)
      twoDimConstrainedQP.domain := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 + r) (by positivity)]
  let g := fun z ↦ ∇ (twoDimConstrainedQP.classicalAugLagrangian x r m l) z
  obtain ⟨hg₁0, hg₁1⟩ := grad_classicalAugLagrangian_twoDimConstrainedQP_coords x hr m l z₁
  obtain ⟨hg₂0, hg₂1⟩ := grad_classicalAugLagrangian_twoDimConstrainedQP_coords x hr m l z₂
  have hd0 : |g z₁ 0 - g z₂ 0| ≤ (1 + r) * |z₁ 0 - z₂ 0| := by
    have hrew : g z₁ 0 - g z₂ 0 = (z₁ 0 - z₂ 0) +
        (max 0 (m 0 + r * (z₁ 0 - 1 / 2)) - max 0 (m 0 + r * (z₂ 0 - 1 / 2))) := by
      dsimp only [g]; rw [hg₁0, hg₂0]; ring
    have hmax := abs_max_zero_sub_le (m 0 + r * (z₁ 0 - 1 / 2)) (m 0 + r * (z₂ 0 - 1 / 2))
    rw [show (m 0 + r * (z₁ 0 - 1 / 2)) - (m 0 + r * (z₂ 0 - 1 / 2)) = r * (z₁ 0 - z₂ 0) by ring,
      abs_mul, abs_of_pos hr] at hmax
    calc |g z₁ 0 - g z₂ 0|
        ≤ |z₁ 0 - z₂ 0| + |max 0 (m 0 + r * (z₁ 0 - 1 / 2)) - max 0 (m 0 + r * (z₂ 0 - 1 / 2))| :=
          hrew ▸ abs_add_le _ _
      _ ≤ |z₁ 0 - z₂ 0| + r * |z₁ 0 - z₂ 0| := add_le_add le_rfl hmax
      _ = (1 + r) * |z₁ 0 - z₂ 0| := by ring
  have hd1 : |g z₁ 1 - g z₂ 1| = (1 + r) * |z₁ 1 - z₂ 1| := by
    have hrew : g z₁ 1 - g z₂ 1 = (1 + r) * (z₁ 1 - z₂ 1) := by
      dsimp only [g]; rw [hg₁1, hg₂1]; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
  have hsq0 : (g z₁ 0 - g z₂ 0) ^ 2 ≤ (1 + r) ^ 2 * (z₁ 0 - z₂ 0) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd0 2
    rwa [sq_abs, mul_pow, sq_abs] at h
  have hsq1 : (g z₁ 1 - g z₂ 1) ^ 2 = (1 + r) ^ 2 * (z₁ 1 - z₂ 1) ^ 2 := by
    have h := congrArg (· ^ 2) hd1
    simpa [sq_abs, mul_pow] using h
  have hnorm_g : ‖g z₁ - g z₂‖ ^ 2 = (g z₁ 0 - g z₂ 0) ^ 2 + (g z₁ 1 - g z₂ 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_z : ‖z₁ - z₂‖ ^ 2 = (z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsq_tot : ‖g z₁ - g z₂‖ ^ 2 ≤ ((1 + r) * ‖z₁ - z₂‖) ^ 2 := by
    rw [hnorm_g, mul_pow, hnorm_z]; linarith
  nlinarith [norm_nonneg (g z₁ - g z₂),
    mul_nonneg (by positivity : 0 ≤ 1 + r) (norm_nonneg (z₁ - z₂))]

private lemma classicalAugLagrangian_twoDimOptPrimal_le (x : ℝ) {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin 2)) :
    twoDimConstrainedQP.classicalAugLagrangian x r twoDimOptMu (twoDimOptLam x)
      (twoDimOptPrimal x) ≤
      twoDimConstrainedQP.classicalAugLagrangian x r twoDimOptMu (twoDimOptLam x) z := by
  let t : ℝ := 1 / 2 + r * (z 0 - 1 / 2)
  have ht_sq : r * (z 0 - 1 / 2) ≤ max 0 t ^ 2 - (1 / 2 : ℝ) ^ 2 := by
    dsimp only [t]
    rcases le_total 0 (1 / 2 + r * (z 0 - 1 / 2)) with ht | ht
    · rw [max_eq_right ht]; nlinarith [sq_nonneg (r * (z 0 - 1 / 2))]
    · rw [max_eq_left ht]; nlinarith [sq_nonneg (r * (z 0 - 1 / 2))]
  have hpen_ge : (1 / 2 : ℝ) * (z 0 - 1 / 2) ≤
      1 / (2 * r) * (max 0 (1 / 2 + r * (z 0 - 1 / 2)) ^ 2 - (1 / 2 : ℝ) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left ht_sq (by positivity : 0 ≤ 1 / (2 * r))
    dsimp only [t] at h
    rwa [show 1 / (2 * r) * (r * (z 0 - 1 / 2)) = (1 / 2 : ℝ) * (z 0 - 1 / 2) by
      have := hr.ne'; field_simp] at h
  have hmax_half : max (0 : ℝ) (1 / 2) = 1 / 2 := by norm_num
  simp only [ParametricConstrainedProgram.classicalAugLagrangian_apply, twoDimConstrainedQP_obj,
    twoDimConstrainedQP_ineqCon, twoDimConstrainedQP_eqCon, Fin.sum_univ_one, twoDimOptPrimal_zero,
    twoDimOptPrimal_one, twoDimOptMu_apply, twoDimOptLam_apply, sub_self, mul_zero,
    zero_pow two_ne_zero, add_zero, hmax_half]
  nlinarith [hpen_ge, sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1 - x),
    mul_nonneg hr.le (sq_nonneg (z 1 - x))]

/-- **Joint 2D non-vacuity witness for classical ICNN-proxy inexact ALM convergence
(`icnn_alm_converges_to_kkt_classical`)**: at $x = 1 / 4$, `twoDimConstrainedQP` simultaneously
satisfies all regularity assumptions, strict closed-ball interiority, active inequality multiplier
$\mu_0 = 1 / 2 > 0$, nonzero equality multiplier $\lambda_0 = -1 / 4 \ne 0$, strictly positive
decaying inner accuracy tolerances $0 < \varepsilon_k \to 0$ with $M_k$-Lipschitz augmented
Lagrangian gradients on `domain` and $\sqrt{2 M_k \varepsilon_k} \to 0$, and all hypotheses and
conclusions of `icnn_alm_converges_to_kkt_classical` via `pointInfNormFicnn`. -/
theorem twoDimConstrainedQP_inexact_alm_joint_witness :
    let x₀ : ℝ := 1 / 4; let yStar : EuclideanSpace ℝ (Fin 2) := twoDimOptPrimal x₀
    let yNext : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ yStar
    let μ : ℕ → Fin 1 → ℝ := fun _ ↦ twoDimOptMu
    let lam : ℕ → Fin 1 → ℝ := fun _ ↦ twoDimOptLam x₀
    let ρ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let M : ℕ → ℝ := fun k ↦ 1 + ρ k
    let ε : ℕ → ℝ := fun k ↦ 1 / (2 * M k * ((k : ℝ) + 1) ^ 2)
    twoDimConstrainedQP.HasCompactFeasible x₀ ∧ twoDimConstrainedQP.HasSmoothFunctions x₀ ∧
    twoDimConstrainedQP.HasLICQOnFeasible x₀ ∧ twoDimConstrainedQP.HasMFCQOnFeasible x₀ ∧
    twoDimConstrainedQP.domain ∈ 𝓝 yStar ∧ 0 < μ 0 0 ∧ lam 0 0 ≠ 0 ∧
    (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ k, LipschitzOnWith (M k).toNNReal
      (fun z ↦ ∇ (twoDimConstrainedQP.classicalAugLagrangian x₀ (ρ k) (μ k) (lam k)) z)
      twoDimConstrainedQP.domain) ∧
    (∀ k, Metric.closedBall (yNext k) (Real.sqrt (2 * ε k / M k)) ⊆
      twoDimConstrainedQP.domain) ∧
    (∀ k, μ (k + 1) = twoDimConstrainedQP.classicalUpdateMu x₀ (ρ k) (μ k) (yNext k) ∧
      lam (k + 1) = twoDimConstrainedQP.almUpdateLam x₀ (ρ k) (lam k) (yNext k)) ∧
    (∀ k, IsMinOn (evalFicnnEuclidean (pointInfNormFicnn yStar))
      twoDimConstrainedQP.domain (yNext k)) ∧
    (∃ (yBar : EuclideanSpace ℝ (Fin 2)) (μBar : Fin 1 → ℝ) (lamBar : Fin 1 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) ∧
      Tendsto (fun m ↦ μ (φ m + 1)) atTop (𝓝 μBar) ∧
      Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) ∧
      twoDimConstrainedQP.IsKKTPoint x₀ yBar μBar lamBar) := by
  intro x₀ yStar yNext μ lam ρ M ε
  have hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num [x₀], by norm_num [x₀]⟩
  have hcomp := hasCompactFeasible_twoDimConstrainedQP hx₀
  have hsmooth := hasSmoothFunctions_twoDimConstrainedQP x₀
  have hlicq := hasLICQOnFeasible_twoDimConstrainedQP x₀
  have hmfcq := hasMFCQOnFeasible_twoDimConstrainedQP x₀
  have hy_dom : ∀ k, yNext k ∈ twoDimConstrainedQP.domain :=
    fun _ ↦ (mem_feasibleSet_twoDimOptPrimal hx₀).1
  have hρ_ge : ∀ k, (1 : ℝ) ≤ ρ k := fun k ↦ by dsimp [ρ]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ zero_lt_one.trans_le (hρ_ge k)
  have hM_ge : ∀ k, (2 : ℝ) ≤ M k := fun k ↦ by dsimp [M]; linarith [hρ_ge k]
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by linarith [hM_ge k]
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by
    dsimp [ε]; exact div_pos zero_lt_one (mul_pos (by linarith [hM_pos k]) (by positivity))
  have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hε_pos k).le)
      (fun k ↦ by
        dsimp only [ε]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [hM_ge k])
      hinv_zero
  have hgrad_rate : Tendsto (fun k ↦ Real.sqrt (2 * M k * ε k)) atTop (𝓝 0) := by
    refine hinv_zero.congr fun k ↦ ?_
    have hsq : 2 * M k * ε k = (1 / ((k : ℝ) + 1)) ^ 2 := by
      dsimp only [ε]
      have hM_ne : M k ≠ 0 := (hM_pos k).ne'
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hM_ne, hk_ne]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hlip : ∀ k, LipschitzOnWith (M k).toNNReal
      (fun z ↦ ∇ (twoDimConstrainedQP.classicalAugLagrangian x₀ (ρ k) (μ k) (lam k)) z)
      twoDimConstrainedQP.domain :=
    fun k ↦ lipschitzOnWith_grad_twoDimConstrainedQP x₀ (hρ_pos k) (μ k) (lam k)
  have hball : ∀ k, Metric.closedBall (yNext k) (Real.sqrt (2 * ε k / M k)) ⊆
      twoDimConstrainedQP.domain := fun k z hz ↦ by
    have hrad_le1 : Real.sqrt (2 * ε k / M k) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ((div_le_one (hM_pos k)).mpr ?_)
      have h2ε : 2 * ε k ≤ 1 := by
        dsimp only [ε]
        rw [mul_one_div, div_le_one (mul_pos (by linarith [hM_pos k]) (by positivity))]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [hM_ge k]
      linarith [hM_ge k]
    have hdist1 : ‖z - yStar‖ ≤ 1 := by
      dsimp only [yNext] at hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact hz.trans hrad_le1
    have hsq1 : (z 0 - 1 / 2) ^ 2 + (z 1 - 1 / 4) ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (norm_nonneg (z - yStar)) hdist1 2
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h
      simpa [yStar, x₀, Real.norm_eq_abs, sq_abs] using h
    rw [twoDimConstrainedQP_domain, mem_ofPred_eq]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hμ_step : ∀ k, μ (k + 1) = twoDimConstrainedQP.classicalUpdateMu x₀ (ρ k) (μ k) (yNext k) :=
    fun k ↦ by ext j; simp [μ, yNext, yStar, x₀]
  have hlam_step : ∀ k, lam (k + 1) = twoDimConstrainedQP.almUpdateLam x₀ (ρ k) (lam k) (yNext k) :=
    fun k ↦ by ext i; simp [lam, yNext, yStar, x₀]
  have hviol_zero : ∀ k, twoDimConstrainedQP.maxConstrViolation x₀ (ρ k) (μ k) (yNext k) = 0 :=
    fun k ↦ (twoDimConstrainedQP.maxConstrViolation_eq_zero_iff x₀ (hρ_pos k)
      (fun _ ↦ by simp [μ]) (yNext k)).mpr
      ⟨fun _ ↦ by simp [yNext, yStar, x₀], fun _ ↦ by simp [yNext, yStar],
        fun _ ↦ by simp [μ, yNext, yStar]⟩
  have hicnn_min : ∀ k, IsMinOn (evalFicnnEuclidean (pointInfNormFicnn yStar))
      twoDimConstrainedQP.domain (yNext k) := fun _ ↦
    isMinOn_iff.mpr fun z _ ↦ by
      dsimp only [yNext]; rw [evalFicnnEuclidean_pointInfNormFicnn_self]
      exact evalFicnnEuclidean_pointInfNormFicnn_nonneg yStar z
  have hproxy : ∀ k,
      (∀ y ∈ twoDimConstrainedQP.domain,
        IsMinOn (evalFicnnEuclidean (pointInfNormFicnn yStar)) twoDimConstrainedQP.domain y →
        twoDimConstrainedQP.classicalAugLagrangian x₀ (ρ k) (μ k) (lam k) y ≤
          sInf (twoDimConstrainedQP.classicalAugLagrangian x₀ (ρ k) (μ k) (lam k) ''
            twoDimConstrainedQP.domain) + ε k) ∨
      (∀ z ∈ twoDimConstrainedQP.domain,
        |twoDimConstrainedQP.classicalAugLagrangian x₀ (ρ k) (μ k) (lam k) z -
          evalFicnnEuclidean (pointInfNormFicnn yStar) z| ≤ ε k / 2) := fun k ↦
    Or.inl fun y _ hy_min ↦ by
      obtain rfl := eq_of_isMinOn_pointInfNormFicnn (hy_dom 0) hy_min
      have hle_inf : twoDimConstrainedQP.classicalAugLagrangian x₀ (ρ k) (μ k) (lam k) yStar ≤
          sInf (twoDimConstrainedQP.classicalAugLagrangian x₀ (ρ k) (μ k) (lam k) ''
            twoDimConstrainedQP.domain) :=
        le_csInf ⟨_, ⟨yStar, hy_dom 0, rfl⟩⟩
          (by rintro _ ⟨z, -, rfl⟩
              exact classicalAugLagrangian_twoDimOptPrimal_le x₀ (hρ_pos k) z)
      linarith [hε_pos k]
  have hmain := (icnn_alm_converges_to_kkt_classical twoDimConstrainedQP hcomp hsmooth hmfcq
    zero_lt_one hρ_ge hε_pos hε_zero hM_pos hgrad_rate).2
    (fun _ ↦ pointInfNormFicnn yStar) (fun _ ↦ isNonnegWeights_pointInfNormFicnn yStar)
    hy_dom hicnn_min hproxy hlip hball hμ_step hlam_step
    (Or.inr ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hviol_zero k).symm),
      fun _ _ ↦ by simp [μ]⟩)
  exact ⟨hcomp, hsmooth, hlicq, hmfcq, domain_mem_nhds_twoDimOptPrimal hx₀,
    by norm_num [μ], by norm_num [lam, x₀], hε_pos, hε_zero, hlip, hball,
    fun k ↦ ⟨hμ_step k, hlam_step k⟩, hicnn_min, hmain.2.1⟩

end TwoDimConstrainedWitness

/-! ### 4. Non-Degenerate 2-Bus, 1-Line ACOPF Benchmark Instantiation -/

section TwoBusAcopfWitness

/-- Lossless 2-bus, 1-line electrical power network (`8` decision variables, `13` operational
inequality constraints, and `4` nonlinear Kirchhoff AC power-flow equations). -/
noncomputable def twoBusAcopfNetwork : AcopfNetwork 2 1 where
  domain := {y : EuclideanSpace ℝ (Fin (4 * 2)) |
    (∀ i : Fin 2, acopfVoltage y i ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) ∧
    (∀ i : Fin 2, acopfAngle y i ∈ Set.Icc (-Real.pi) Real.pi) ∧
    (∀ i : Fin 2, acopfActiveGen y i ∈ Set.Icc 0 2) ∧
    (∀ i : Fin 2, acopfReactiveGen y i ∈ Set.Icc (-1) 1)}
  conductance := 0; susceptance := Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 1
  costQuad := fun _ ↦ 1; costLin := fun _ ↦ 1; costConst := 0
  vMin := fun _ ↦ 9 / 10; vMax := fun _ ↦ 11 / 10
  pgMin := 0; pgMax := fun _ ↦ 2; qgMin := fun _ ↦ -1; qgMax := fun _ ↦ 1
  lineFrom := fun _ ↦ 0; lineTo := fun _ ↦ 1; lineG := 0; lineB := fun _ ↦ -1; sMax := fun _ ↦ 2

/-- Asymmetric active/reactive bus load pair $P_D = (1, 1/2)$, $Q_D = (0, 0)$ for the 2-bus ACOPF
benchmark. -/
noncomputable def twoBusLoad : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun i ↦ if i = 0 then 1 else 1 / 2, 0)

/-- Balanced flat-voltage operating state $V = (1, 1)$, $\theta = (0, 0)$, $P_G = (1, 1/2)$,
$Q_G = (0, 0)$ in `EuclideanSpace ℝ (Fin (4 * 2))`. -/
noncomputable def twoBusFlatDispatch : EuclideanSpace ℝ (Fin (4 * 2)) :=
  WithLp.toLp 2 fun k ↦
    if k.val < 2 then 1 else if k.val < 4 then 0
    else if k.val = 4 then 1 else if k.val = 5 then 1 / 2 else 0

private lemma twoBusFlatDispatch_voltage (i : Fin 2) : acopfVoltage twoBusFlatDispatch i = 1 := by
  fin_cases i <;> rfl
private lemma twoBusFlatDispatch_angle (i : Fin 2) : acopfAngle twoBusFlatDispatch i = 0 := by
  fin_cases i <;> rfl
private lemma twoBusFlatDispatch_activeGen (i : Fin 2) :
    acopfActiveGen twoBusFlatDispatch i = twoBusLoad.1 i := by fin_cases i <;> rfl
private lemma twoBusFlatDispatch_reactiveGen (i : Fin 2) :
    acopfReactiveGen twoBusFlatDispatch i = 0 := by fin_cases i <;> rfl

private lemma isCompact_twoBusAcopf_domain :
    IsCompact (acopfProgram twoBusAcopfNetwork).domain := by
  let box : Fin (4 * 2) → Set ℝ := fun k ↦
    if k.val < 2 then Set.Icc (9 / 10 : ℝ) (11 / 10)
    else if k.val < 4 then Set.Icc (-Real.pi) Real.pi
    else if k.val < 6 then Set.Icc 0 2 else Set.Icc (-1) 1
  have hbox_comp : IsCompact (Set.pi Set.univ box) := isCompact_univ_pi fun k ↦ by
    dsimp only [box]; split_ifs <;> exact isCompact_Icc
  have himg : (WithLp.toLp 2) '' Set.pi Set.univ box =
      (acopfProgram twoBusAcopfNetwork).domain := by
    ext y; rw [mem_image]
    refine ⟨fun ⟨v, hv, hvy⟩ ↦ ?_, fun ⟨hV, hθ, hP, hQ⟩ ↦ ⟨WithLp.ofLp y, ?_, rfl⟩⟩
    · subst hvy
      have hv' : ∀ k : Fin (4 * 2), v k ∈ box k := fun k ↦ Set.mem_pi.mp hv k (mem_univ k)
      exact ⟨fun i ↦ by fin_cases i; exacts [hv' ⟨0, by omega⟩, hv' ⟨1, by omega⟩],
        fun i ↦ by fin_cases i; exacts [hv' ⟨2, by omega⟩, hv' ⟨3, by omega⟩],
        fun i ↦ by fin_cases i; exacts [hv' ⟨4, by omega⟩, hv' ⟨5, by omega⟩],
        fun i ↦ by fin_cases i; exacts [hv' ⟨6, by omega⟩, hv' ⟨7, by omega⟩]⟩
    · rw [Set.mem_pi]; intro k _
      fin_cases k; exacts [hV 0, hV 1, hθ 0, hθ 1, hP 0, hP 1, hQ 0, hQ 1]
  exact himg ▸ hbox_comp.image (PiLp.continuous_toLp 2 (fun _ : Fin (4 * 2) ↦ ℝ))

private lemma twoBus_active_balance (i : Fin 2) :
    acopfActiveGen twoBusFlatDispatch i - twoBusLoad.1 i -
      ∑ j : Fin 2, acopfVoltage twoBusFlatDispatch i * acopfVoltage twoBusFlatDispatch j *
        (0 * Real.cos (acopfAngle twoBusFlatDispatch i - acopfAngle twoBusFlatDispatch j) +
          twoBusAcopfNetwork.susceptance i j *
            Real.sin (acopfAngle twoBusFlatDispatch i - acopfAngle twoBusFlatDispatch j)) = 0 := by
  rw [twoBusFlatDispatch_activeGen, sub_self, Fin.sum_univ_two, twoBusFlatDispatch_angle,
    twoBusFlatDispatch_angle, twoBusFlatDispatch_angle]
  norm_num [Real.sin_zero]

private lemma twoBus_reactive_balance (i : Fin 2) :
    acopfReactiveGen twoBusFlatDispatch i - (0 : ℝ) -
      ∑ j : Fin 2, acopfVoltage twoBusFlatDispatch i * acopfVoltage twoBusFlatDispatch j *
        (0 * Real.sin (acopfAngle twoBusFlatDispatch i - acopfAngle twoBusFlatDispatch j) -
          twoBusAcopfNetwork.susceptance i j *
            Real.cos (acopfAngle twoBusFlatDispatch i - acopfAngle twoBusFlatDispatch j)) = 0 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [twoBusFlatDispatch_reactiveGen, Fin.sum_univ_two, twoBusFlatDispatch_voltage,
      twoBusFlatDispatch_voltage, twoBusFlatDispatch_angle, twoBusFlatDispatch_angle]
    have h0 : twoBusAcopfNetwork.susceptance 0 0 = -1 := rfl
    have h1 : twoBusAcopfNetwork.susceptance 0 1 = 1 := rfl
    rw [h0, h1]; norm_num [Real.cos_zero, Real.sin_zero]
  · rw [twoBusFlatDispatch_reactiveGen, Fin.sum_univ_two, twoBusFlatDispatch_voltage,
      twoBusFlatDispatch_voltage, twoBusFlatDispatch_angle, twoBusFlatDispatch_angle]
    have h0 : twoBusAcopfNetwork.susceptance 1 0 = 1 := rfl
    have h1 : twoBusAcopfNetwork.susceptance 1 1 = -1 := rfl
    rw [h0, h1]; norm_num [Real.cos_zero, Real.sin_zero]

private lemma isFeasible_twoBusFlatDispatch :
    (acopfProgram twoBusAcopfNetwork).IsFeasible twoBusLoad twoBusFlatDispatch := by
  rw [ParametricConstrainedProgram.isFeasible_iff]
  refine ⟨⟨fun i ↦ by rw [twoBusFlatDispatch_voltage]; exact ⟨by norm_num, by norm_num⟩,
      fun i ↦ by rw [twoBusFlatDispatch_angle]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      fun i ↦ by rw [twoBusFlatDispatch_activeGen]; fin_cases i <;> norm_num [twoBusLoad],
      fun i ↦ by rw [twoBusFlatDispatch_reactiveGen]; exact ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩
  · intro idx; fin_cases idx
    iterate 12 (first
      | (change (0 : ℝ) - 1 ≤ 0; norm_num) | (change (0 : ℝ) - 1 / 2 ≤ 0; norm_num)
      | (change (1 : ℝ) - 2 ≤ 0; norm_num) | (change (1 / 2 : ℝ) - 2 ≤ 0; norm_num)
      | (change (-1 : ℝ) - 0 ≤ 0; norm_num) | (change (9 / 10 : ℝ) - 1 ≤ 0; norm_num)
      | (change (1 : ℝ) - 11 / 10 ≤ 0; norm_num))
    change (0 * (1 : ℝ) ^ 2 -
        1 * 1 * (0 * Real.cos ((0 : ℝ) - 0) + (-1) * Real.sin ((0 : ℝ) - 0))) ^ 2 +
      ((-(-1 : ℝ)) * (1 : ℝ) ^ 2 -
        1 * 1 * (0 * Real.sin ((0 : ℝ) - 0) - (-1) * Real.cos ((0 : ℝ) - 0))) ^ 2 -
      (2 : ℝ) ^ 2 ≤ 0
    norm_num [Real.cos_zero, Real.sin_zero]
  · intro idx; fin_cases idx
    · exact twoBus_active_balance 0
    · exact twoBus_active_balance 1
    · exact twoBus_reactive_balance 0
    · exact twoBus_reactive_balance 1

/-- `acopfProgram twoBusAcopfNetwork` satisfies `HasSmoothFunctions twoBusLoad`. -/
theorem hasSmoothFunctions_twoBusAcopfNetwork :
    (acopfProgram twoBusAcopfNetwork).HasSmoothFunctions twoBusLoad :=
  hasSmoothFunctions_acopfProgram twoBusAcopfNetwork twoBusLoad

/-- `acopfProgram twoBusAcopfNetwork` satisfies `HasCompactFeasible twoBusLoad`: its ambient 8D
operating box is compact, `twoBusFlatDispatch` is feasible for all 13 operational limits and all 4
nonlinear Kirchhoff power-flow equations, and the feasible set is compact. -/
theorem hasCompactFeasible_twoBusAcopfNetwork :
    (acopfProgram twoBusAcopfNetwork).HasCompactFeasible twoBusLoad := by
  have hsmooth := hasSmoothFunctions_twoBusAcopfNetwork
  exact ⟨isCompact_twoBusAcopf_domain, ⟨twoBusFlatDispatch, isFeasible_twoBusFlatDispatch⟩,
    (acopfProgram twoBusAcopfNetwork).isCompact_feasibleSet_of_continuousOn
      isCompact_twoBusAcopf_domain
      (fun j ↦ (hsmooth.2.1 j).continuous.continuousOn)
      (fun i ↦ (hsmooth.2.2 i).continuous.continuousOn)⟩

end TwoBusAcopfWitness

end Papers.arxiv_2505_04037
