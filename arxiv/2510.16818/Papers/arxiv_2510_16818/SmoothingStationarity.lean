module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2510_16818.Smoothing

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convergence of SBAL Stationary Points (Theorem 4.2)

Proof of Theorem 4.2 for "A Surrogate Value Function Formulation for
Bilevel Optimization" (Xu, Dai, Liu, and Ma, `arXiv:2510.16818v1`), showing that any
accumulation point of KKT stationary points of the smoothed barrier augmented Lagrangian
subproblems `(SVF_{r,\rho})` with uniformly bounded multipliers as `r → 0` and `ρ → \bar{ρ} > 0`
is a C-stationary point of `(SVF)`, formalized under standard Lean axioms.

## Main declarations

- `BilevelProgram.toSVFSmoothNLP`, `BilevelProgram.toSVFSmoothNLP_isFeasible_iff`,
  `BilevelProgram.toSVFSmoothNLP_isKKTPoint_iff_isSVFSmoothStationary`.
- `BilevelProgram.isCStationarySVF_of_tendsto_isSVFSmoothStationary` (Theorem 4.2).

## Source correspondence

Anchored to `SPALapproxVP-251019.tex`:
- Section 4: Theorem 4.2 and its proof via Lemma 4.1(3) and
  equation `(4.11)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2510_16818

namespace BilevelProgram
variable {d l m : ℕ}

private lemma diff_lowerGradY_x {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) :
    DifferentiableAt ℝ (fun x' ↦ P.lowerGradY x' u) x :=
  (ContDiffAt.comp x ((hsm.2.2.1.contDiffAt).of_le le_rfl)
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero

private lemma diff_lowerConGradY_x {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) :
    DifferentiableAt ℝ (fun x' ↦ P.lowerConGradY i x' u) x :=
  (ContDiffAt.comp x (((hsm.2.2.2 i).contDiffAt).of_le le_rfl)
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero

private lemma diff_lowerGradY_u {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) :
    DifferentiableAt ℝ (fun u' ↦ P.lowerGradY x u') u :=
  (ContDiffAt.comp u ((hsm.2.2.1.contDiffAt).of_le le_rfl)
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

private lemma diff_lowerConGradY_u {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) :
    DifferentiableAt ℝ (fun u' ↦ P.lowerConGradY i x u') u :=
  (ContDiffAt.comp u (((hsm.2.2.2 i).contDiffAt).of_le le_rfl)
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

private lemma hasFDerivAt_sbalPhi_x {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun x' ↦ P.sbalPhi r rho x' u s)
      ((fderiv ℝ (fun x' ↦ P.lowerGradY x' u + ∑ i,
          (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x' u) x) +
        ∑ i, (fderiv ℝ (fun x' ↦ P.sbalKappa i x' u (s i) r rho / rho) x).smulRight
          (P.lowerConGradY i x u)) x := by
  have hxslice : DifferentiableAt ℝ (fun x' ↦ (x', u)) x :=
    differentiableAt_id.prodMk (differentiableAt_const u)
  have hfy_diff : DifferentiableAt ℝ (fun x' ↦ P.lowerGradY x' u) x := P.diff_lowerGradY_x hsm x u
  have hgy_diff : ∀ i, DifferentiableAt ℝ (fun x' ↦ P.lowerConGradY i x' u) x := fun i ↦
    P.diff_lowerConGradY_x hsm i x u
  have hgx_diff : ∀ i, DifferentiableAt ℝ (fun x' ↦ P.lowerCon i (x', u)) x := fun i ↦
    (((hsm.2.1 i).differentiable one_ne_zero) (x, u)).comp x hxslice
  have hkappa_deriv : ∀ i, HasFDerivAt (fun x' ↦ P.sbalKappa i x' u (s i) r rho / rho)
      (fderiv ℝ (fun x' ↦ P.sbalKappa i x' u (s i) r rho / rho) x) x := fun i ↦
    (((P.hasFDerivAt_sbalKappa_x i hr hrho x u (s i)
      (hgx_diff i)).const_mul rho⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ div_eq_inv_mul _ _)).differentiableAt.hasFDerivAt
  have hterm : ∀ i, HasFDerivAt
      (fun x' ↦ (P.sbalKappa i x' u (s i) r rho / rho) • P.lowerConGradY i x' u)
      ((P.sbalKappa i x u (s i) r rho / rho) • fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x +
        (fderiv ℝ (fun x' ↦ P.sbalKappa i x' u (s i) r rho / rho) x).smulRight
          (P.lowerConGradY i x u)) x := fun i ↦ (hkappa_deriv i).smul (hgy_diff i).hasFDerivAt
  have hsum : HasFDerivAt
      (fun x' ↦ ∑ i, (P.sbalKappa i x' u (s i) r rho / rho) • P.lowerConGradY i x' u)
      (∑ i, ((P.sbalKappa i x u (s i) r rho / rho) • fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x +
        (fderiv ℝ (fun x' ↦ P.sbalKappa i x' u (s i) r rho / rho) x).smulRight
          (P.lowerConGradY i x u))) x := HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfixed : fderiv ℝ (fun x' ↦ P.lowerGradY x' u + ∑ i,
      (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x' u) x =
      fderiv ℝ (fun x' ↦ P.lowerGradY x' u) x + ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
        fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x := by
    have hs1 : ∀ i ∈ Finset.univ, HasFDerivAt
        (fun x' ↦ (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x' u)
        ((P.sbalKappa i x u (s i) r rho / rho) •
          fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x) x :=
      fun i _ ↦ (hgy_diff i).hasFDerivAt.const_smul (P.sbalKappa i x u (s i) r rho / rho)
    exact (hfy_diff.hasFDerivAt.add (HasFDerivAt.fun_sum hs1)).fderiv
  have hphi := hfy_diff.hasFDerivAt.add hsum
  simp_rw [Finset.sum_add_distrib] at hphi
  rw [← add_assoc, ← hfixed] at hphi
  exact hphi

private lemma hasFDerivAt_sbalPhi_u {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun u' ↦ P.sbalPhi r rho x u' s)
      ((fderiv ℝ (fun u' ↦ P.lowerGradY x u' + ∑ i,
          (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x u') u) +
        ∑ i, (fderiv ℝ (fun u' ↦ P.sbalKappa i x u' (s i) r rho / rho) u).smulRight
          (P.lowerConGradY i x u)) u := by
  have huslice : DifferentiableAt ℝ (fun u' ↦ (x, u')) u :=
    (differentiableAt_const x).prodMk differentiableAt_id
  have hfy_diff : DifferentiableAt ℝ (fun u' ↦ P.lowerGradY x u') u := P.diff_lowerGradY_u hsm x u
  have hgy_diff : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerConGradY i x u') u := fun i ↦
    P.diff_lowerConGradY_u hsm i x u
  have hgu_diff : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u := fun i ↦
    (((hsm.2.1 i).differentiable one_ne_zero) (x, u)).comp u huslice
  have hkappa_deriv : ∀ i, HasFDerivAt (fun u' ↦ P.sbalKappa i x u' (s i) r rho / rho)
      (fderiv ℝ (fun u' ↦ P.sbalKappa i x u' (s i) r rho / rho) u) u := fun i ↦
    (((P.hasFDerivAt_sbalKappa_u i hr hrho x u (s i)
      (hgu_diff i)).const_mul rho⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ div_eq_inv_mul _ _)).differentiableAt.hasFDerivAt
  have hterm : ∀ i, HasFDerivAt
      (fun u' ↦ (P.sbalKappa i x u' (s i) r rho / rho) • P.lowerConGradY i x u')
      ((P.sbalKappa i x u (s i) r rho / rho) • fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u +
        (fderiv ℝ (fun u' ↦ P.sbalKappa i x u' (s i) r rho / rho) u).smulRight
          (P.lowerConGradY i x u)) u := fun i ↦ (hkappa_deriv i).smul (hgy_diff i).hasFDerivAt
  have hsum : HasFDerivAt
      (fun u' ↦ ∑ i, (P.sbalKappa i x u' (s i) r rho / rho) • P.lowerConGradY i x u')
      (∑ i, ((P.sbalKappa i x u (s i) r rho / rho) • fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u +
        (fderiv ℝ (fun u' ↦ P.sbalKappa i x u' (s i) r rho / rho) u).smulRight
          (P.lowerConGradY i x u))) u := HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfixed : fderiv ℝ (fun u' ↦ P.lowerGradY x u' + ∑ i,
      (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x u') u =
      fderiv ℝ (fun u' ↦ P.lowerGradY x u') u + ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
        fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u := by
    have hs1 : ∀ i ∈ Finset.univ, HasFDerivAt
        (fun u' ↦ (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x u')
        ((P.sbalKappa i x u (s i) r rho / rho) •
          fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u) u :=
      fun i _ ↦ (hgy_diff i).hasFDerivAt.const_smul (P.sbalKappa i x u (s i) r rho / rho)
    exact (hfy_diff.hasFDerivAt.add (HasFDerivAt.fun_sum hs1)).fderiv
  have hphi := hfy_diff.hasFDerivAt.add hsum
  simp_rw [Finset.sum_add_distrib] at hphi
  rw [← add_assoc, ← hfixed] at hphi
  exact hphi

private lemma fderiv_sbalPhi_x_adjoint_eq {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin l)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.sbalPhi r rho x' u s) x) μ =
      ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' u + ∑ i,
        (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x' u) x) μ +
      ∑ i, ((P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
        (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradX i x u := by
  have hxslice : DifferentiableAt ℝ (fun x' ↦ (x', u)) x :=
    differentiableAt_id.prodMk (differentiableAt_const u)
  have hgx_diff : ∀ i, DifferentiableAt ℝ (fun x' ↦ P.lowerCon i (x', u)) x := fun i ↦
    (((hsm.2.1 i).differentiable one_ne_zero) (x, u)).comp x hxslice
  refine ext_inner_right ℝ fun dx ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, (P.hasFDerivAt_sbalPhi_x hsm hr hrho x u s).fderiv,
    add_apply, sum_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, inner_sum, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hkd : fderiv ℝ (fun x' ↦ P.sbalKappa i x' u (s i) r rho / rho) x =
      rho⁻¹ • ((P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
        fderiv ℝ (fun x' ↦ P.lowerCon i (x', u)) x) :=
    (((P.hasFDerivAt_sbalKappa_x i hr hrho x u (s i)
      (hgx_diff i)).const_mul rho⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ div_eq_inv_mul _ _)).fderiv
  rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, real_inner_smul_right, hkd,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← inner_grad₁_eq_fderiv (P.lowerCon i) x dx u, ← lowerConGradX_def,
    real_inner_comm μ (P.lowerConGradY i x u)]
  field_simp [hrho.ne']

private lemma fderiv_sbalPhi_u_adjoint_eq {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin l)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.sbalPhi r rho x u' s) u) μ =
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY x u' + ∑ i,
        (P.sbalKappa i x u (s i) r rho / rho) • P.lowerConGradY i x u') u) μ +
      ∑ i, ((P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
        (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradY i x u := by
  have huslice : DifferentiableAt ℝ (fun u' ↦ (x, u')) u :=
    (differentiableAt_const x).prodMk differentiableAt_id
  have hgu_diff : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u := fun i ↦
    (((hsm.2.1 i).differentiable one_ne_zero) (x, u)).comp u huslice
  refine ext_inner_right ℝ fun du ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, (P.hasFDerivAt_sbalPhi_u hsm hr hrho x u s).fderiv,
    add_apply, sum_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, inner_sum, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hkd : fderiv ℝ (fun u' ↦ P.sbalKappa i x u' (s i) r rho / rho) u =
      rho⁻¹ • ((P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
        fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u) :=
    (((P.hasFDerivAt_sbalKappa_u i hr hrho x u (s i)
      (hgu_diff i)).const_mul rho⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ div_eq_inv_mul _ _)).fderiv
  rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, real_inner_smul_right, hkd,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← inner_grad₂_eq_fderiv (P.lowerCon i) x u du, ← lowerConGradY_def,
    real_inner_comm μ (P.lowerConGradY i x u)]
  field_simp [hrho.ne']

private lemma continuous_fderiv_gradY_x {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    (i : Fin m) : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun x' ↦ P.lowerConGradY i x' p.2) p.1) := by
  have hcont_f : Continuous (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.lowerConGradY i p.1 p.2)) := (hsm.2.2.2 i).continuous_fderiv one_ne_zero
  have heq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l),
      fderiv ℝ (fun x' ↦ P.lowerConGradY i x' p.2) p.1 =
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerConGradY i p.1 p.2) p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) := by
    intro p
    have hdiff : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerConGradY i p.1 p.2) p := (hsm.2.2.2 i).differentiable one_ne_zero p
    have hinl : HasFDerivAt (fun x' ↦ (x', p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact (hdiff.hasFDerivAt.comp p.1 hinl).fderiv
  simp_rw [heq]
  exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin l))).flip
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin l)))).continuous).comp hcont_f

private lemma continuous_fderiv_lowerGradY_x {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun x' ↦ P.lowerGradY x' p.2) p.1) := by
  have hcont_f : Continuous (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.lowerGradY p.1 p.2)) := hsm.2.2.1.continuous_fderiv one_ne_zero
  have heq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l),
      fderiv ℝ (fun x' ↦ P.lowerGradY x' p.2) p.1 =
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerGradY p.1 p.2) p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) := by
    intro p
    have hdiff : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerGradY p.1 p.2) p := hsm.2.2.1.differentiable one_ne_zero p
    have hinl : HasFDerivAt (fun x' ↦ (x', p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact (hdiff.hasFDerivAt.comp p.1 hinl).fderiv
  simp_rw [heq]
  exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin l))).flip
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin l)))).continuous).comp hcont_f

private lemma continuous_fderiv_gradY_u {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    (i : Fin m) : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun u' ↦ P.lowerConGradY i p.1 u') p.2) := by
  have hcont_f : Continuous (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.lowerConGradY i p.1 p.2)) := (hsm.2.2.2 i).continuous_fderiv one_ne_zero
  have heq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l),
      fderiv ℝ (fun u' ↦ P.lowerConGradY i p.1 u') p.2 =
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerConGradY i p.1 p.2) p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) := by
    intro p
    have hdiff : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerConGradY i p.1 p.2) p := (hsm.2.2.2 i).differentiable one_ne_zero p
    have hinr : HasFDerivAt (fun u' ↦ (p.1, u'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (hdiff.hasFDerivAt.comp p.2 hinr).fderiv
  simp_rw [heq]
  exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin l))
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin l))).flip
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin l)))).continuous).comp hcont_f

private lemma continuous_fderiv_lowerGradY_u {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun u' ↦ P.lowerGradY p.1 u') p.2) := by
  have hcont_f : Continuous (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
      P.lowerGradY p.1 p.2)) := hsm.2.2.1.continuous_fderiv one_ne_zero
  have heq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l),
      fderiv ℝ (fun u' ↦ P.lowerGradY p.1 u') p.2 =
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerGradY p.1 p.2) p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) := by
    intro p
    have hdiff : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
          P.lowerGradY p.1 p.2) p := hsm.2.2.1.differentiable one_ne_zero p
    have hinr : HasFDerivAt (fun u' ↦ (p.1, u'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin l))) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (hdiff.hasFDerivAt.comp p.2 hinr).fderiv
  simp_rw [heq]
  exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin l))
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin l))).flip
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin l)))).continuous).comp hcont_f

private lemma adjoint_kktMapY_x_eq {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (c : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' u + ∑ i,
      c i • P.lowerConGradY i x' u) x) μ =
    ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' u) x) μ +
      ∑ i, c i • ContinuousLinearMap.adjoint
        (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x) μ := by
  have hfy_diff := P.diff_lowerGradY_x hsm x u
  have hgy_diff : ∀ i, DifferentiableAt ℝ (fun x' ↦ P.lowerConGradY i x' u) x := fun i ↦
    P.diff_lowerConGradY_x hsm i x u
  have hfd : fderiv ℝ (fun x' ↦ P.lowerGradY x' u + ∑ i, c i • P.lowerConGradY i x' u) x =
      fderiv ℝ (fun x' ↦ P.lowerGradY x' u) x +
        ∑ i, c i • fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x := by
    have hs1 : ∀ i ∈ Finset.univ, HasFDerivAt (fun x' ↦ c i • P.lowerConGradY i x' u)
        (c i • fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x) x :=
      fun i _ ↦ (hgy_diff i).hasFDerivAt.const_smul (c i)
    exact (hfy_diff.hasFDerivAt.add (HasFDerivAt.fun_sum hs1)).fderiv
  rw [hfd, map_add, map_sum, add_apply, sum_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

private lemma adjoint_kktMapY_u_eq {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (c : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY x u' + ∑ i,
      c i • P.lowerConGradY i x u') u) μ =
    ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY x u') u) μ +
      ∑ i, c i • ContinuousLinearMap.adjoint
        (fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u) μ := by
  have hfy_diff := P.diff_lowerGradY_u hsm x u
  have hgy_diff : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerConGradY i x u') u := fun i ↦
    P.diff_lowerConGradY_u hsm i x u
  have hfd : fderiv ℝ (fun u' ↦ P.lowerGradY x u' + ∑ i, c i • P.lowerConGradY i x u') u =
      fderiv ℝ (fun u' ↦ P.lowerGradY x u') u +
        ∑ i, c i • fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u := by
    have hs1 : ∀ i ∈ Finset.univ, HasFDerivAt (fun u' ↦ c i • P.lowerConGradY i x u')
        (c i • fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u) u :=
      fun i _ ↦ (hgy_diff i).hasFDerivAt.const_smul (c i)
    exact (hfy_diff.hasFDerivAt.add (HasFDerivAt.fun_sum hs1)).fderiv
  rw [hfd, map_add, map_sum, add_apply, sum_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

private lemma continuous_grad₁_pair {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {φ : E₁ × E₂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ (x', p.2)) p.1) := by
  have hcont_f : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have heq : ∀ p : E₁ × E₂, gradient (fun x' ↦ φ (x', p.2)) p.1 =
      (InnerProductSpace.toDual ℝ E₁).symm
        ((fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) := by
    intro p; rw [gradient]; congr 1
    have hinl : HasFDerivAt (fun x' ↦ (x', p.2)) (ContinuousLinearMap.inl ℝ E₁ E₂) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hinl).fderiv
  simp_rw [heq]
  exact (InnerProductSpace.toDual ℝ E₁).symm.continuous.comp
    ((((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
      (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous).comp hcont_f)

private lemma continuous_grad₂_pair' {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] {φ : E₁ × E₂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : E₁ × E₂ ↦ gradient (fun y' ↦ φ (p.1, y')) p.2) := by
  have hcont_f : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have heq : ∀ p : E₁ × E₂, gradient (fun y' ↦ φ (p.1, y')) p.2 =
      (InnerProductSpace.toDual ℝ E₂).symm
        ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) := by
    intro p; rw [gradient]; congr 1
    have hinr : HasFDerivAt (fun y' ↦ (p.1, y')) (ContinuousLinearMap.inr ℝ E₁ E₂) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hinr).fderiv
  simp_rw [heq]
  exact (InnerProductSpace.toDual ℝ E₂).symm.continuous.comp
    ((((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip
      (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous).comp hcont_f)

private lemma exists_tendsto_of_eventually_abs_le {ι : Type*} (uF : Ultrafilter ι)
    {f : ι → ℝ} {M : ℝ} (hf : ∀ᶠ k in uF, |f k| ≤ M) :
    ∃ a : ℝ, Tendsto f uF (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (uF.map f)
    (le_principal_iff.2 (hf.mono fun _ hk ↦ abs_le.1 hk))
  exact ⟨a, ha⟩

private lemma exists_tendsto_of_eventually_norm_le {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (uF : Ultrafilter ι) {f : ι → E} {M : ℝ}
    (hf : ∀ᶠ k in uF, ‖f k‖ ≤ M) : ∃ a : E, Tendsto f uF (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : E) M).ultrafilter_le_nhds (uF.map f)
    (le_principal_iff.2 (hf.mono fun _ hk ↦ by simpa [Metric.mem_closedBall, dist_zero_right]))
  exact ⟨a, ha⟩

private lemma tendsto_finset_sum_uF {ι κ E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset κ) {lF : Filter ι} {f : κ → ι → E} {a : κ → E}
    (hf : ∀ i ∈ s, Tendsto (f i) lF (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) lF (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma tendsto_sbalSlack_uF {P : BilevelProgram d l m} (i : Fin m)
    (hg : Continuous (P.lowerCon i)) {ι : Type*} {uF : Filter ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → EuclideanSpace ℝ (Fin l)}
    {s : ι → EuclideanSpace ℝ (Fin m)} {r rho : ι → ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} {rhoBar : ℝ}
    (hx : Tendsto x uF (𝓝 xBar)) (hu : Tendsto u uF (𝓝 uBar)) (hs : Tendsto s uF (𝓝 sBar))
    (hr : Tendsto r uF (𝓝 0)) (hrho : Tendsto rho uF (𝓝 rhoBar)) :
    Tendsto (fun k ↦ P.sbalSlack i (x k) (u k) (s k i) (r k) (rho k)) uF
      (𝓝 (P.sbalSlack i xBar uBar (sBar i) 0 rhoBar)) := by
  have hsi : Tendsto (fun k ↦ s k i) uF (𝓝 (sBar i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sBar).comp hs
  have ha : Tendsto (fun k ↦ rho k * s k i + P.lowerCon i (x k, u k)) uF
      (𝓝 (rhoBar * sBar i + P.lowerCon i (xBar, uBar))) :=
    (hrho.mul hsi).add ((hg.tendsto (xBar, uBar)).comp (hx.prodMk_nhds hu))
  have hrad : Tendsto (fun k ↦ (rho k * s k i + P.lowerCon i (x k, u k)) ^ 2 +
      4 * r k * rho k) uF
      (𝓝 ((rhoBar * sBar i + P.lowerCon i (xBar, uBar)) ^ 2 + 4 * 0 * rhoBar)) :=
    (ha.pow 2).add ((tendsto_const_nhds.mul hr).mul hrho)
  exact (tendsto_const_nhds.mul (hrad.sqrt.sub ha)).congr fun _ ↦ rfl

private lemma tendsto_sbalKappa_uF {P : BilevelProgram d l m} (i : Fin m)
    (hg : Continuous (P.lowerCon i)) {ι : Type*} {uF : Filter ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → EuclideanSpace ℝ (Fin l)}
    {s : ι → EuclideanSpace ℝ (Fin m)} {r rho : ι → ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin l)}
    {sBar : EuclideanSpace ℝ (Fin m)} {rhoBar : ℝ}
    (hx : Tendsto x uF (𝓝 xBar)) (hu : Tendsto u uF (𝓝 uBar)) (hs : Tendsto s uF (𝓝 sBar))
    (hr : Tendsto r uF (𝓝 0)) (hrho : Tendsto rho uF (𝓝 rhoBar)) :
    Tendsto (fun k ↦ P.sbalKappa i (x k) (u k) (s k i) (r k) (rho k)) uF
      (𝓝 (P.sbalKappa i xBar uBar (sBar i) 0 rhoBar)) := by
  have hsi : Tendsto (fun k ↦ s k i) uF (𝓝 (sBar i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sBar).comp hs
  have ha : Tendsto (fun k ↦ rho k * s k i + P.lowerCon i (x k, u k)) uF
      (𝓝 (rhoBar * sBar i + P.lowerCon i (xBar, uBar))) :=
    (hrho.mul hsi).add ((hg.tendsto (xBar, uBar)).comp (hx.prodMk_nhds hu))
  have hrad : Tendsto (fun k ↦ (rho k * s k i + P.lowerCon i (x k, u k)) ^ 2 +
      4 * r k * rho k) uF
      (𝓝 ((rhoBar * sBar i + P.lowerCon i (xBar, uBar)) ^ 2 + 4 * 0 * rhoBar)) :=
    (ha.pow 2).add ((tendsto_const_nhds.mul hr).mul hrho)
  exact (tendsto_const_nhds.mul (hrad.sqrt.add ha)).congr fun _ ↦ rfl

private lemma sbalKappa_beta_combine {z kap rho b muG : ℝ} (hz : 0 < z) (hk : 0 < kap)
    (hrho : 0 < rho) (hdiv : kap * muG / (z + kap) - rho * b * z / (z + kap) = 0) :
    kap * muG / (rho * (z + kap)) + b * (kap / (z + kap)) = b := by
  have hpos : 0 < z + kap := add_pos hz hk
  have hkp : kap * muG / (z + kap) = rho * b * z / (z + kap) := sub_eq_zero.1 hdiv
  have hkp' : kap * muG / (rho * (z + kap)) = b * z / (z + kap) := by
    rw [div_mul_eq_div_div_swap, hkp]; field_simp [hrho.ne', hpos.ne']
  rw [hkp']; field_simp [hpos.ne']

private lemma sbal_stat_x_rewrite {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d))
    (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ)
    (hstat : P.IsSVFSmoothStationary r rho x y u s lam0 lam μ β) :
    P.upperGradX x y +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' u) x) μ +
      ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x) μ +
      ∑ i, β i • P.lowerConGradX i x u +
      lam0 • (P.lowerGradX x y - P.lowerGradX x u) +
      ∑ i, lam i • P.lowerConGradX i x y = 0 := by
  have hadj := P.fderiv_sbalPhi_x_adjoint_eq hsm hr hrho x u s μ
  have hsplit := P.adjoint_kktMapY_x_eq hsm x u
    (fun i ↦ P.sbalKappa i x u (s i) r rho / rho) μ
  have h0 := hstat.2.2.2.2.2.1
  rw [hadj, hsplit] at h0
  have hsum_comb :
      ∑ i, ((P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
        (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradX i x u +
      ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradX i x u =
      ∑ i, β i • P.lowerConGradX i x u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, sbalKappa_beta_combine (P.sbalSlack_pos i x u (s i) r rho hr hrho)
      (P.sbalKappa_pos i x u (s i) r rho hr hrho) hrho (hstat.2.2.2.2.2.2.2.2 i)]
  rw [← hsum_comb]
  have hreassoc : P.upperGradX x y +
      (ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' u) x) μ +
        ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
          ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x) μ +
        ∑ i, (P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ /
          (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradX i x u) +
      ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradX i x u +
      lam0 • (P.lowerGradX x y - P.lowerGradX x u) +
      ∑ i, lam i • P.lowerConGradX i x y =
      P.upperGradX x y +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' u) x) μ +
      ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' u) x) μ +
      (∑ i, (P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ /
        (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradX i x u +
      ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradX i x u) +
      lam0 • (P.lowerGradX x y - P.lowerGradX x u) +
      ∑ i, lam i • P.lowerConGradX i x y := by abel
  exact hreassoc ▸ h0

private lemma sbal_stat_u_rewrite {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin d))
    (y u : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ)
    (hstat : P.IsSVFSmoothStationary r rho x y u s lam0 lam μ β) :
    -(lam0 • P.lowerGradY x u) +
      ∑ i, β i • P.lowerConGradY i x u +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY x u') u) μ +
      ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u) μ = 0 := by
  have hadj := P.fderiv_sbalPhi_u_adjoint_eq hsm hr hrho x u s μ
  have hsplit := P.adjoint_kktMapY_u_eq hsm x u
    (fun i ↦ P.sbalKappa i x u (s i) r rho / rho) μ
  have h0 := hstat.2.2.2.2.2.2.2.1
  rw [hadj, hsplit] at h0
  have hsum_comb :
      ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradY i x u +
      ∑ i, ((P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
        (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradY i x u =
      ∑ i, β i • P.lowerConGradY i x u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm, ← add_smul, sbalKappa_beta_combine (P.sbalSlack_pos i x u (s i) r rho hr hrho)
      (P.sbalKappa_pos i x u (s i) r rho hr hrho) hrho (hstat.2.2.2.2.2.2.2.2 i)]
  rw [← hsum_comb]
  have hreassoc : -(lam0 • P.lowerGradY x u) +
      ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradY i x u +
      (ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY x u') u) μ +
        ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
          ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u) μ +
        ∑ i, (P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ /
          (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradY i x u) =
      -(lam0 • P.lowerGradY x u) +
      (∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradY i x u +
      ∑ i, (P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ /
        (rho * (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
        P.lowerConGradY i x u) +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY x u') u) μ +
      ∑ i, (P.sbalKappa i x u (s i) r rho / rho) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerConGradY i x u') u) μ := by abel
  exact hreassoc ▸ h0

/-! ### Canonical `Optimization.NonlinearProgram` Bridge for `(SVF_{r,\rho})` -/

/-- Canonical `Optimization.NonlinearProgram` representation of the smoothed SBAL subproblem
`(SVF_{r,\rho})` (`\min_{x,y,u,s} F(x,y)` subject to `\phi^{r,\rho}(x,u,s) = 0`,
`\psi^{r,\rho}(x,u,s) = 0`, `f(x,y) - f(x,u) ≤ 0`, `g(x,y) ≤ 0`). -/
noncomputable def toSVFSmoothNLP (P : BilevelProgram d l m) (r rho : ℝ) :
    Optimization.NonlinearProgram (SVFPoint d l m) (Fin l ⊕ Fin m) (Unit ⊕ Fin m) where
  obj q := P.upperObj (q.1, q.2.1)
  eqCon := Sum.elim (fun j q ↦ P.sbalPhi r rho q.1 q.2.2.1 q.2.2.2 j)
    (fun i q ↦ P.sbalPsi r rho q.1 q.2.2.1 q.2.2.2 i)
  ineqCon := Sum.elim (fun _ q ↦ -(P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1)))
    (fun i q ↦ -P.lowerCon i (q.1, q.2.1))

/-- Definitional unfolding of `toSVFSmoothNLP`. -/
theorem toSVFSmoothNLP_def (P : BilevelProgram d l m) (r rho : ℝ) :
    P.toSVFSmoothNLP r rho =
      { obj := fun q ↦ P.upperObj (q.1, q.2.1)
        eqCon := Sum.elim (fun j q ↦ P.sbalPhi r rho q.1 q.2.2.1 q.2.2.2 j)
          (fun i q ↦ P.sbalPsi r rho q.1 q.2.2.1 q.2.2.2 i)
        ineqCon := Sum.elim (fun _ q ↦ -(P.lowerObj (q.1, q.2.1) - P.lowerObj (q.1, q.2.2.1)))
          (fun i q ↦ -P.lowerCon i (q.1, q.2.1)) } := rfl

/-- Feasibility for `toSVFSmoothNLP` agrees with `IsSVFSmoothFeasible`. -/
theorem toSVFSmoothNLP_isFeasible_iff (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.toSVFSmoothNLP r rho).IsFeasible (x, y, u, s) ↔
      P.IsSVFSmoothFeasible r rho x y u s := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isSVFSmoothFeasible_def,
    mem_sbalLowerSolSet_iff, isLowerFeasible_def]
  simp only [toSVFSmoothNLP, Sum.forall, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff,
    Left.nonneg_neg_iff]
  refine ⟨fun ⟨⟨hphi, hpsi⟩, hf, hg⟩ ↦ ⟨hf, ⟨PiLp.ext hphi, PiLp.ext hpsi⟩, hg⟩,
    fun ⟨hf, ⟨hphi, hpsi⟩, hg⟩ ↦
      ⟨⟨fun j ↦ by simp [hphi], fun i ↦ by simp [hpsi]⟩, hf, hg⟩⟩

private lemma svfPoint_dual_eq_zero_iff (L : StrongDual ℝ (SVFPoint d l m)) :
    L = 0 ↔ (∀ dx, L (dx, 0, 0, 0) = 0) ∧ (∀ dy, L (0, dy, 0, 0) = 0) ∧
      (∀ du, L (0, 0, du, 0) = 0) ∧ (∀ ds, L (0, 0, 0, ds) = 0) := by
  refine ⟨fun h ↦ by simp [h], fun ⟨hx, hy, hu, hs⟩ ↦ ContinuousLinearMap.ext fun q ↦ ?_⟩
  rcases q with ⟨dx, dy, du, ds⟩
  have hdecomp : ((dx, dy, du, ds) : SVFPoint d l m) =
      (dx, 0, 0, 0) + (0, dy, 0, 0) + (0, 0, du, 0) + (0, 0, 0, ds) := by ext <;> simp
  rw [hdecomp, map_add, map_add, map_add, hx, hy, hu, hs]; simp

private lemma fderiv_svfPoint_slices {h : SVFPoint d l m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hh : DifferentiableAt ℝ h (x, y, u, s)) :
    (∀ dx, fderiv ℝ h (x, y, u, s) (dx, 0, 0, 0) =
      fderiv ℝ (fun x' ↦ h (x', y, u, s)) x dx) ∧
    (∀ dy, fderiv ℝ h (x, y, u, s) (0, dy, 0, 0) =
      fderiv ℝ (fun y' ↦ h (x, y', u, s)) y dy) ∧
    (∀ du, fderiv ℝ h (x, y, u, s) (0, 0, du, 0) =
      fderiv ℝ (fun u' ↦ h (x, y, u', s)) u du) ∧
    (∀ ds, fderiv ℝ h (x, y, u, s) (0, 0, 0, ds) =
      fderiv ℝ (fun s' ↦ h (x, y, u, s')) s ds) := by
  refine ⟨fun dx ↦ ?_, fun dy ↦ ?_, fun du ↦ ?_, fun ds ↦ ?_⟩
  · have emb := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) (y, u, s) x)
    have hcomp : HasFDerivAt (fun x' ↦ h (x', y, u, s))
        ((fderiv ℝ h (x, y, u, s)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) x :=
      (hh.hasFDerivAt.comp x emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.fderiv]; rfl
  · have emb := (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) (u, s) y))
    have hcomp : HasFDerivAt (fun y' ↦ h (x, y', u, s))
        ((fderiv ℝ h (x, y, u, s)).comp
          (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ _).prod 0))) y :=
      (hh.hasFDerivAt.comp y emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.fderiv]; rfl
  · have emb := (hasFDerivAt_const (𝕜 := ℝ) x u).prodMk ((hasFDerivAt_const (𝕜 := ℝ) y u).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) s u)))
    have hcomp : HasFDerivAt (fun u' ↦ h (x, y, u', s))
        ((fderiv ℝ h (x, y, u, s)).comp (ContinuousLinearMap.prod 0
          (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ _).prod 0)))) u :=
      (hh.hasFDerivAt.comp u emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.fderiv]; rfl
  · have emb := (hasFDerivAt_const (𝕜 := ℝ) x s).prodMk ((hasFDerivAt_const (𝕜 := ℝ) y s).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) u s).prodMk (hasFDerivAt_id (𝕜 := ℝ) s)))
    have hcomp : HasFDerivAt (fun s' ↦ h (x, y, u, s'))
        ((fderiv ℝ h (x, y, u, s)).comp (ContinuousLinearMap.prod 0
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0
            (ContinuousLinearMap.id ℝ _))))) s :=
      (hh.hasFDerivAt.comp s emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.fderiv]; rfl

private lemma diffAt_toSVFSmoothNLP {P : BilevelProgram d l m} (hsm : P.IsLowerSmooth)
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hF : DifferentiableAt ℝ P.upperObj (x, y)) :
    DifferentiableAt ℝ (P.toSVFSmoothNLP r rho).obj (x, y, u, s) ∧
    (∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).eqCon k) (x, y, u, s)) ∧
    (∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).ineqCon k) (x, y, u, s)) := by
  let q0 : SVFPoint d l m := (x, y, u, s)
  have hxy : DifferentiableAt ℝ (fun q : SVFPoint d l m ↦ (q.1, q.2.1)) q0 :=
    differentiableAt_fst.prodMk (differentiableAt_snd.fst)
  have hxu : DifferentiableAt ℝ (fun q : SVFPoint d l m ↦ (q.1, q.2.2.1)) q0 :=
    differentiableAt_fst.prodMk (differentiableAt_snd.snd.fst)
  have hqs : ∀ i : Fin m, DifferentiableAt ℝ (fun q : SVFPoint d l m ↦ q.2.2.2 i) q0 :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).differentiableAt.comp q0
      (differentiableAt_snd.snd.snd)
  have ha : ∀ i : Fin m, DifferentiableAt ℝ
      (fun q : SVFPoint d l m ↦ rho * q.2.2.2 i + P.lowerCon i (q.1, q.2.2.1)) q0 :=
    fun i ↦ ((hqs i).const_mul rho).add (((hsm.2.1 i).differentiable one_ne_zero _).comp q0 hxu)
  have hrad : ∀ i : Fin m, DifferentiableAt ℝ
      (fun q : SVFPoint d l m ↦
        (rho * q.2.2.2 i + P.lowerCon i (q.1, q.2.2.1)) ^ 2 + 4 * r * rho) q0 :=
    fun i ↦ (((ha i).pow 2).add_const (4 * r * rho))
  have hz : ∀ i : Fin m, DifferentiableAt ℝ
      (fun q : SVFPoint d l m ↦ P.sbalSlack i q.1 q.2.2.1 (q.2.2.2 i) r rho) q0 := fun i ↦ by
    have hpos : 0 < (rho * s i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho := by positivity
    exact (((hrad i).sqrt hpos.ne').sub (ha i)).const_mul (1 / 2 : ℝ)
  have hkap : ∀ i : Fin m, DifferentiableAt ℝ
      (fun q : SVFPoint d l m ↦ P.sbalKappa i q.1 q.2.2.1 (q.2.2.2 i) r rho) q0 := fun i ↦ by
    have hpos : 0 < (rho * s i + P.lowerCon i (x, u)) ^ 2 + 4 * r * rho := by positivity
    exact (((hrad i).sqrt hpos.ne').add (ha i)).const_mul (1 / 2 : ℝ)
  refine ⟨by dsimp only [toSVFSmoothNLP]; exact hF.comp q0 hxy, ?_, ?_⟩
  · rintro (j | i)
    · dsimp only [toSVFSmoothNLP, Sum.elim_inl]
      have hphi_vec : DifferentiableAt ℝ
          (fun q : SVFPoint d l m ↦ P.sbalPhi r rho q.1 q.2.2.1 q.2.2.2) q0 := by
        refine ((hsm.2.2.1.differentiable one_ne_zero _).comp q0 hxu).add
          (DifferentiableAt.fun_sum fun i _ ↦ ?_)
        have hk_i : HasFDerivAt
            (fun q : SVFPoint d l m ↦ P.sbalKappa i q.1 q.2.2.1 (q.2.2.2 i) r rho / rho) _ q0 :=
          ((hkap i).hasFDerivAt.const_mul rho⁻¹).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ div_eq_inv_mul _ _)
        have hg_i : DifferentiableAt ℝ
            (fun q : SVFPoint d l m ↦ P.lowerConGradY i q.1 q.2.2.1) q0 :=
          ((hsm.2.2.2 i).differentiable one_ne_zero _).comp q0 hxu
        have hsmul_i : HasFDerivAt (fun q : SVFPoint d l m ↦
            (P.sbalKappa i q.1 q.2.2.1 (q.2.2.2 i) r rho / rho) •
              P.lowerConGradY i q.1 q.2.2.1) _ q0 :=
          (hk_i.smul hg_i.hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        exact hsmul_i.differentiableAt
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).differentiableAt.comp q0 hphi_vec
    · dsimp only [toSVFSmoothNLP, Sum.elim_inr, sbalPsi_apply]
      exact (hz i).add (((hsm.2.1 i).differentiable one_ne_zero _).comp q0 hxu)
  · rintro (_ | i)
    · dsimp only [toSVFSmoothNLP, Sum.elim_inl]
      exact (((hsm.1.differentiable one_ne_zero _).comp q0 hxy).sub
        ((hsm.1.differentiable one_ne_zero _).comp q0 hxu)).neg
    · dsimp only [toSVFSmoothNLP, Sum.elim_inr]
      exact (((hsm.2.1 i).differentiable one_ne_zero _).comp q0 hxy).neg

private lemma hasFDerivAt_sbalPhi_s {P : BilevelProgram d l m} {r rho : ℝ}
    (hr : 0 < r) (hrho : 0 < rho)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun s' ↦ P.sbalPhi r rho x u s')
      (∑ i, ((P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).smulRight (P.lowerConGradY i x u)) s := by
  have hterm : ∀ i ∈ Finset.univ, HasFDerivAt
      (fun s' : EuclideanSpace ℝ (Fin m) ↦
        (P.sbalKappa i x u (s' i) r rho / rho) • P.lowerConGradY i x u)
      (((P.sbalKappa i x u (s i) r rho /
        (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).smulRight (P.lowerConGradY i x u)) s := by
    intro i _
    have hk : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦
        P.sbalKappa i x u (s' i) r rho / rho)
        ((P.sbalKappa i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i) s := by
      refine (((P.hasFDerivAt_sbalKappa_s i hr hrho x u s).const_mul rho⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun s' ↦ ?_)).congr_fderiv ?_
      · dsimp only; rw [div_eq_inv_mul]
      · rw [smul_smul]; congr 1; field_simp [hrho.ne']
    exact hk.smul_const (P.lowerConGradY i x u)
  refine ((HasFDerivAt.fun_sum hterm).const_add (P.lowerGradY x u)).congr_of_eventuallyEq
    (Eventually.of_forall fun s' ↦ ?_)
  dsimp only [Finset.sum_apply]; rw [sbalPhi_def]

private noncomputable abbrev toSVFSmoothLagFDeriv (P : BilevelProgram d l m) (r rho : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y u : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (lam0 : ℝ) (lam : Fin m → ℝ)
    (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) : StrongDual ℝ (SVFPoint d l m) :=
  fderiv ℝ (P.toSVFSmoothNLP r rho).obj (x, y, u, s) -
    ∑ k, Sum.elim (fun j ↦ -μ j) (fun i ↦ -β i) k •
      fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon k) (x, y, u, s) -
    ∑ k, Sum.elim (fun _ ↦ lam0) lam k •
      fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon k) (x, y, u, s)

private lemma toSVFSmoothLagFDeriv_x_iff {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)}
    (hd_obj : DifferentiableAt ℝ (P.toSVFSmoothNLP r rho).obj (x, y, u, s))
    (hd_eq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).eqCon k) (x, y, u, s))
    (hd_ineq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).ineqCon k) (x, y, u, s))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) :
    (∀ dx, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (dx, 0, 0, 0) = 0) ↔
      P.upperGradX x y +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.sbalPhi r rho x' u s) x) μ +
        ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradX i x u +
        lam0 • (P.lowerGradX x y - P.lowerGradX x u) +
        ∑ i, lam i • P.lowerConGradX i x y = 0 := by
  have hphi_x := (P.hasFDerivAt_sbalPhi_x hsm hr hrho x u s).differentiableAt
  have hfx_y : DifferentiableAt ℝ (fun x' ↦ P.lowerObj (x', y)) x :=
    DifferentiableAt.fst_slice (hsm.1.differentiable one_ne_zero (x, y))
  have hfx_u : DifferentiableAt ℝ (fun x' ↦ P.lowerObj (x', u)) x :=
    DifferentiableAt.fst_slice (hsm.1.differentiable one_ne_zero (x, u))
  have hgx_u : ∀ i, DifferentiableAt ℝ (fun x' ↦ P.lowerCon i (x', u)) x := fun i ↦
    DifferentiableAt.fst_slice ((hsm.2.1 i).differentiable one_ne_zero (x, u))
  have heval : ∀ dx, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (dx, 0, 0, 0) =
      ⟪P.upperGradX x y +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.sbalPhi r rho x' u s) x) μ +
        ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradX i x u +
        lam0 • (P.lowerGradX x y - P.lowerGradX x u) +
        ∑ i, lam i • P.lowerConGradX i x y, dx⟫_ℝ := by
    intro dx
    simp only [toSVFSmoothLagFDeriv, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, Sum.elim_inl, Sum.elim_inr, sub_apply,
      add_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [(fderiv_svfPoint_slices hd_obj).1 dx]
    have hsum_phi : ∑ j : Fin l, -μ j *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inl j)) (x, y, u, s) (dx, 0, 0, 0) =
        -⟪ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.sbalPhi r rho x' u s) x) μ,
          dx⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(fderiv_svfPoint_slices (hd_eq (Sum.inl j))).1 dx]
      have hj : HasFDerivAt (fun x' ↦ P.sbalPhi r rho x' u s j)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).comp
            (fderiv ℝ (fun x' ↦ P.sbalPhi r rho x' u s) x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).hasFDerivAt.comp x hphi_x.hasFDerivAt
      dsimp only [toSVFSmoothNLP, Sum.elim_inl]
      rw [hj.fderiv, ContinuousLinearMap.comp_apply]; simp [mul_comm]
    have hsum_psi : ∑ i : Fin m, -β i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inr i)) (x, y, u, s) (dx, 0, 0, 0) =
        -⟪∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradX i x u, dx⟫_ℝ := by
      rw [sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(fderiv_svfPoint_slices (hd_eq (Sum.inr i))).1 dx]
      have hpsi_x : HasFDerivAt (fun x' ↦ P.sbalSlack i x' u (s i) r rho + P.lowerCon i (x', u))
          ((P.sbalKappa i x u (s i) r rho /
            (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
            fderiv ℝ (fun x' ↦ P.lowerCon i (x', u)) x) x := by
        have h0 := (P.hasFDerivAt_sbalSlack_x i hr hrho x u (s i) (hgx_u i)).add
          (hgx_u i).hasFDerivAt
        have hD_pos := add_pos (P.sbalSlack_pos i x u (s i) r rho hr hrho)
          (P.sbalKappa_pos i x u (s i) r rho hr hrho)
        refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_fderiv ?_
        · dsimp only [Pi.add_apply]
        · nth_rw 2 [← one_smul ℝ (fderiv ℝ (fun x' ↦ P.lowerCon i (x', u)) x)]
          rw [← add_smul]; congr 1
          field_simp [hD_pos.ne']; ring
      dsimp only [toSVFSmoothNLP, Sum.elim_inr, sbalPsi_apply]
      rw [hpsi_x.fderiv, smul_apply, smul_eq_mul, real_inner_smul_left, lowerConGradX_def,
        inner_grad₁_eq_fderiv]; ring
    have hineq0 : fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inl ())) (x, y, u, s)
        (dx, 0, 0, 0) = -⟪P.lowerGradX x y - P.lowerGradX x u, dx⟫_ℝ := by
      rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inl ()))).1 dx]
      dsimp only [toSVFSmoothNLP, Sum.elim_inl]
      have hd0 := (hfx_y.hasFDerivAt.sub hfx_u.hasFDerivAt).neg
      have hd0' : HasFDerivAt (fun x' ↦ -(P.lowerObj (x', y) - P.lowerObj (x', u)))
          (-(fderiv ℝ (fun x' ↦ P.lowerObj (x', y)) x -
            fderiv ℝ (fun x' ↦ P.lowerObj (x', u)) x)) x :=
        hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hd0'.fderiv, neg_apply, sub_apply, inner_sub_left, lowerGradX_def, lowerGradX_def,
        inner_grad₁_eq_fderiv, inner_grad₁_eq_fderiv]
    have hsum_ineq : ∑ i : Fin m, lam i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inr i)) (x, y, u, s) (dx, 0, 0, 0) =
        -⟪∑ i, lam i • P.lowerConGradX i x y, dx⟫_ℝ := by
      rw [sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inr i))).1 dx]
      dsimp only [toSVFSmoothNLP, Sum.elim_inr]
      rw [fderiv_fun_neg, neg_apply, real_inner_smul_left, lowerConGradX_def,
        inner_grad₁_eq_fderiv]; ring
    rw [hsum_phi, hsum_psi, hineq0, hsum_ineq]
    dsimp only [toSVFSmoothNLP]
    rw [← inner_grad₁_eq_fderiv P.upperObj x dx y, ← upperGradX_def]
    simp only [inner_add_left, real_inner_smul_left]; ring
  simp_rw [heval]
  exact ⟨fun h ↦ ext_inner_right ℝ fun dx ↦ by rw [h dx, inner_zero_left],
    fun h dx ↦ by rw [h, inner_zero_left]⟩

private lemma toSVFSmoothLagFDeriv_y_iff {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) {r rho : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)}
    (hd_obj : DifferentiableAt ℝ (P.toSVFSmoothNLP r rho).obj (x, y, u, s))
    (hd_eq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).eqCon k) (x, y, u, s))
    (hd_ineq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).ineqCon k) (x, y, u, s))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) :
    (∀ dy, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (0, dy, 0, 0) = 0) ↔
      P.upperGradY x y + lam0 • P.lowerGradY x y + ∑ i, lam i • P.lowerConGradY i x y = 0 := by
  have hfy_y : DifferentiableAt ℝ (fun y' ↦ P.lowerObj (x, y')) y :=
    DifferentiableAt.snd_slice (hsm.1.differentiable one_ne_zero (x, y))
  have heval : ∀ dy, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (0, dy, 0, 0) =
      ⟪P.upperGradY x y + lam0 • P.lowerGradY x y +
        ∑ i, lam i • P.lowerConGradY i x y, dy⟫_ℝ := by
    intro dy
    simp only [toSVFSmoothLagFDeriv, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, Sum.elim_inl, Sum.elim_inr, sub_apply,
      add_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [(fderiv_svfPoint_slices hd_obj).2.1 dy]
    have hphi0 : ∑ j : Fin l, -μ j *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inl j)) (x, y, u, s) (0, dy, 0, 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [(fderiv_svfPoint_slices (hd_eq (Sum.inl j))).2.1 dy]
        dsimp only [toSVFSmoothNLP, Sum.elim_inl]; simp
    have hpsi0 : ∑ i : Fin m, -β i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inr i)) (x, y, u, s) (0, dy, 0, 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [(fderiv_svfPoint_slices (hd_eq (Sum.inr i))).2.1 dy]
        dsimp only [toSVFSmoothNLP, Sum.elim_inr]; simp
    have hineq0 : fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inl ())) (x, y, u, s)
        (0, dy, 0, 0) = -⟪P.lowerGradY x y, dy⟫_ℝ := by
      rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inl ()))).2.1 dy]
      dsimp only [toSVFSmoothNLP, Sum.elim_inl]
      have hd0 : HasFDerivAt (fun y' ↦ -(P.lowerObj (x, y') - P.lowerObj (x, u)))
          (-(fderiv ℝ (fun y' ↦ P.lowerObj (x, y')) y)) y :=
        (hfy_y.hasFDerivAt.sub_const (P.lowerObj (x, u))).neg
      rw [hd0.fderiv, neg_apply, lowerGradY_def, inner_grad₂_eq_fderiv]
    have hsum_ineq : ∑ i : Fin m, lam i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inr i)) (x, y, u, s) (0, dy, 0, 0) =
        -⟪∑ i, lam i • P.lowerConGradY i x y, dy⟫_ℝ := by
      rw [sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inr i))).2.1 dy]
      dsimp only [toSVFSmoothNLP, Sum.elim_inr]
      rw [fderiv_fun_neg, neg_apply, real_inner_smul_left, lowerConGradY_def,
        inner_grad₂_eq_fderiv]; ring
    rw [hphi0, hpsi0, hineq0, hsum_ineq]
    dsimp only [toSVFSmoothNLP]
    rw [← inner_grad₂_eq_fderiv P.upperObj x y dy, ← upperGradY_def]
    simp only [inner_add_left, real_inner_smul_left]; ring
  simp_rw [heval]
  exact ⟨fun h ↦ ext_inner_right ℝ fun dy ↦ by rw [h dy, inner_zero_left],
    fun h dy ↦ by rw [h, inner_zero_left]⟩

private lemma toSVFSmoothLagFDeriv_u_iff {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)}
    (hd_obj : DifferentiableAt ℝ (P.toSVFSmoothNLP r rho).obj (x, y, u, s))
    (hd_eq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).eqCon k) (x, y, u, s))
    (hd_ineq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).ineqCon k) (x, y, u, s))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) :
    (∀ du, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (0, 0, du, 0) = 0) ↔
      -(lam0 • P.lowerGradY x u) +
        ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradY i x u +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.sbalPhi r rho x u' s) u) μ = 0 := by
  have hphi_u := (P.hasFDerivAt_sbalPhi_u hsm hr hrho x u s).differentiableAt
  have hfu_u : DifferentiableAt ℝ (fun u' ↦ P.lowerObj (x, u')) u :=
    DifferentiableAt.snd_slice (hsm.1.differentiable one_ne_zero (x, u))
  have hgu_u : ∀ i, DifferentiableAt ℝ (fun u' ↦ P.lowerCon i (x, u')) u := fun i ↦
    DifferentiableAt.snd_slice ((hsm.2.1 i).differentiable one_ne_zero (x, u))
  have heval : ∀ du, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (0, 0, du, 0) =
      ⟪-(lam0 • P.lowerGradY x u) +
        ∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradY i x u +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.sbalPhi r rho x u' s) u) μ, du⟫_ℝ := by
    intro du
    simp only [toSVFSmoothLagFDeriv, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, Sum.elim_inl, Sum.elim_inr, sub_apply,
      add_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [(fderiv_svfPoint_slices hd_obj).2.2.1 du]
    have hobj0 : fderiv ℝ (fun u' ↦ (P.toSVFSmoothNLP r rho).obj (x, y, u', s)) u du = 0 := by
      dsimp only [toSVFSmoothNLP]; simp
    have hsum_phi : ∑ j : Fin l, -μ j *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inl j)) (x, y, u, s) (0, 0, du, 0) =
        -⟪ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.sbalPhi r rho x u' s) u) μ,
          du⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(fderiv_svfPoint_slices (hd_eq (Sum.inl j))).2.2.1 du]
      have hj : HasFDerivAt (fun u' ↦ P.sbalPhi r rho x u' s j)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).comp
            (fderiv ℝ (fun u' ↦ P.sbalPhi r rho x u' s) u)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).hasFDerivAt.comp u hphi_u.hasFDerivAt
      dsimp only [toSVFSmoothNLP, Sum.elim_inl]
      rw [hj.fderiv, ContinuousLinearMap.comp_apply]; simp [mul_comm]
    have hsum_psi : ∑ i : Fin m, -β i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inr i)) (x, y, u, s) (0, 0, du, 0) =
        -⟪∑ i, (β i * (P.sbalKappa i x u (s i) r rho /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho))) •
          P.lowerConGradY i x u, du⟫_ℝ := by
      rw [sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(fderiv_svfPoint_slices (hd_eq (Sum.inr i))).2.2.1 du]
      have hpsi_u : HasFDerivAt (fun u' ↦ P.sbalSlack i x u' (s i) r rho + P.lowerCon i (x, u'))
          ((P.sbalKappa i x u (s i) r rho /
            (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) •
            fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u) u := by
        have h0 := (P.hasFDerivAt_sbalSlack_u i hr hrho x u (s i) (hgu_u i)).add
          (hgu_u i).hasFDerivAt
        have hD_pos := add_pos (P.sbalSlack_pos i x u (s i) r rho hr hrho)
          (P.sbalKappa_pos i x u (s i) r rho hr hrho)
        refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_fderiv ?_
        · dsimp only [Pi.add_apply]
        · nth_rw 2 [← one_smul ℝ (fderiv ℝ (fun u' ↦ P.lowerCon i (x, u')) u)]
          rw [← add_smul]; congr 1
          field_simp [hD_pos.ne']; ring
      dsimp only [toSVFSmoothNLP, Sum.elim_inr, sbalPsi_apply]
      rw [hpsi_u.fderiv, smul_apply, smul_eq_mul, real_inner_smul_left, lowerConGradY_def,
        inner_grad₂_eq_fderiv]; ring
    have hineq0 : fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inl ())) (x, y, u, s)
        (0, 0, du, 0) = ⟪P.lowerGradY x u, du⟫_ℝ := by
      rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inl ()))).2.2.1 du]
      dsimp only [toSVFSmoothNLP, Sum.elim_inl]
      have hd0 : HasFDerivAt (fun u' ↦ -(P.lowerObj (x, y) - P.lowerObj (x, u')))
          (fderiv ℝ (fun u' ↦ P.lowerObj (x, u')) u) u := by
        refine (hfu_u.hasFDerivAt.const_sub (P.lowerObj (x, y))).neg.congr_fderiv ?_
        simp
      rw [hd0.fderiv, lowerGradY_def, inner_grad₂_eq_fderiv]
    have hsum_ineq : ∑ i : Fin m, lam i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inr i)) (x, y, u, s) (0, 0, du, 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inr i))).2.2.1 du]
        dsimp only [toSVFSmoothNLP, Sum.elim_inr]; simp
    rw [hobj0, hsum_phi, hsum_psi, hineq0, hsum_ineq]
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left]; ring
  simp_rw [heval]
  exact ⟨fun h ↦ ext_inner_right ℝ fun du ↦ by rw [h du, inner_zero_left],
    fun h du ↦ by rw [h, inner_zero_left]⟩

private lemma toSVFSmoothLagFDeriv_s_iff {P : BilevelProgram d l m}
    {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)}
    (hd_obj : DifferentiableAt ℝ (P.toSVFSmoothNLP r rho).obj (x, y, u, s))
    (hd_eq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).eqCon k) (x, y, u, s))
    (hd_ineq : ∀ k, DifferentiableAt ℝ ((P.toSVFSmoothNLP r rho).ineqCon k) (x, y, u, s))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) :
    (∀ ds, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (0, 0, 0, ds) = 0) ↔
      ∀ i, (P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) -
        (rho * β i * P.sbalSlack i x u (s i) r rho) /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) = 0 := by
  have hphi_s := P.hasFDerivAt_sbalPhi_s hr hrho x u s
  have heval : ∀ ds, P.toSVFSmoothLagFDeriv r rho x y u s lam0 lam μ β (0, 0, 0, ds) =
      ∑ i : Fin m, ((P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho) -
        (rho * β i * P.sbalSlack i x u (s i) r rho) /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) * ds i := by
    intro ds
    simp only [toSVFSmoothLagFDeriv, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, Sum.elim_inl, Sum.elim_inr, sub_apply,
      add_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [(fderiv_svfPoint_slices hd_obj).2.2.2 ds]
    have hobj0 : fderiv ℝ (fun s' ↦ (P.toSVFSmoothNLP r rho).obj (x, y, u, s')) s ds = 0 := by
      dsimp only [toSVFSmoothNLP]; simp
    have hineq0 : fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inl ())) (x, y, u, s)
        (0, 0, 0, ds) = 0 := by
      rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inl ()))).2.2.2 ds]
      dsimp only [toSVFSmoothNLP, Sum.elim_inl]; simp
    have hsum_ineq : ∑ i : Fin m, lam i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).ineqCon (Sum.inr i)) (x, y, u, s) (0, 0, 0, ds) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [(fderiv_svfPoint_slices (hd_ineq (Sum.inr i))).2.2.2 ds]
        dsimp only [toSVFSmoothNLP, Sum.elim_inr]; simp
    have hsum_phi : ∑ j : Fin l, -μ j *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inl j)) (x, y, u, s) (0, 0, 0, ds) =
        -∑ i : Fin m, ((P.sbalKappa i x u (s i) r rho * ⟪P.lowerConGradY i x u, μ⟫_ℝ) /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) * ds i := by
      have h1 : ∑ j : Fin l, -μ j *
          fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inl j)) (x, y, u, s) (0, 0, 0, ds) =
          -⟪μ, fderiv ℝ (fun s' ↦ P.sbalPhi r rho x u s') s ds⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(fderiv_svfPoint_slices (hd_eq (Sum.inl j))).2.2.2 ds]
        have hj : HasFDerivAt (fun s' ↦ P.sbalPhi r rho x u s' j)
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).comp
              (fderiv ℝ (fun s' ↦ P.sbalPhi r rho x u s') s)) s :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) j).hasFDerivAt.comp s
            hphi_s.differentiableAt.hasFDerivAt
        dsimp only [toSVFSmoothNLP, Sum.elim_inl]
        rw [hj.fderiv, ContinuousLinearMap.comp_apply]; simp [mul_comm]
      rw [h1, hphi_s.fderiv, sum_apply, inner_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, real_inner_smul_right,
        real_inner_comm (P.lowerConGradY i x u) μ]
      have hproj : EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i ds = ds i := rfl
      rw [hproj]; ring
    have hsum_psi : ∑ i : Fin m, -β i *
        fderiv ℝ ((P.toSVFSmoothNLP r rho).eqCon (Sum.inr i)) (x, y, u, s) (0, 0, 0, ds) =
        ∑ i : Fin m, ((rho * β i * P.sbalSlack i x u (s i) r rho) /
          (P.sbalSlack i x u (s i) r rho + P.sbalKappa i x u (s i) r rho)) * ds i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(fderiv_svfPoint_slices (hd_eq (Sum.inr i))).2.2.2 ds]
      dsimp only [toSVFSmoothNLP, Sum.elim_inr, sbalPsi_apply]
      have hpsi_s := (P.hasFDerivAt_sbalSlack_s i hr hrho x u s).add_const (P.lowerCon i (x, u))
      rw [hpsi_s.fderiv, smul_apply, smul_eq_mul]
      have hproj : EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i ds = ds i := rfl
      rw [hproj]; ring
    rw [hobj0, hineq0, hsum_ineq, hsum_phi, hsum_psi]
    simp only [sub_mul, Finset.sum_sub_distrib]; ring
  simp_rw [heval]
  refine ⟨fun h i ↦ ?_, fun h ds ↦ Finset.sum_eq_zero fun i _ ↦ by rw [h i, zero_mul]⟩
  have hi := h (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  simpa [Pi.single_apply] using hi

/-- Exact equivalence between `Optimization.NonlinearProgram.IsKKTPoint` of `toSVFSmoothNLP`
(with multiplier sign convention `(-μ, -β)` on equality constraints and `(λ_0, λ)` on inequality
constraints) and `IsSVFSmoothStationary` (`(4.8)–(4.11)`). -/
theorem toSVFSmoothNLP_isKKTPoint_iff_isSVFSmoothStationary {P : BilevelProgram d l m}
    (hsm : P.IsLowerSmooth) {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho)
    {x : EuclideanSpace ℝ (Fin d)} {y u : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hF : DifferentiableAt ℝ P.upperObj (x, y))
    (lam0 : ℝ) (lam : Fin m → ℝ) (μ : EuclideanSpace ℝ (Fin l)) (β : Fin m → ℝ) :
    (P.toSVFSmoothNLP r rho).IsKKTPoint (x, y, u, s)
      (Sum.elim (fun j ↦ -μ j) (fun i ↦ -β i)) (Sum.elim (fun _ ↦ lam0) lam) ↔
      P.IsSVFSmoothStationary r rho x y u s lam0 lam μ β := by
  obtain ⟨hd_obj, hd_eq, hd_ineq⟩ := diffAt_toSVFSmoothNLP hsm hr hrho (u := u) (s := s) hF
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, toSVFSmoothNLP_isFeasible_iff,
    isSVFSmoothStationary_def, svfPoint_dual_eq_zero_iff]
  have hnn_iff : (∀ j : Unit ⊕ Fin m, 0 ≤ Sum.elim (fun _ ↦ lam0) lam j) ↔
      0 ≤ lam0 ∧ ∀ i, 0 ≤ lam i := by simp [Sum.forall]
  have hcs_iff : (∀ j : Unit ⊕ Fin m,
      Sum.elim (fun _ ↦ lam0) lam j * (P.toSVFSmoothNLP r rho).ineqCon j (x, y, u, s) = 0) ↔
      lam0 * (P.lowerObj (x, y) - P.lowerObj (x, u)) = 0 ∧
      ∀ i, lam i * P.lowerCon i (x, y) = 0 := by
    simp only [toSVFSmoothNLP, Sum.forall, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff,
      mul_neg, neg_eq_zero]
  rw [hnn_iff, hcs_iff,
    toSVFSmoothLagFDeriv_x_iff hsm hr hrho hd_obj hd_eq hd_ineq lam0 lam μ β,
    toSVFSmoothLagFDeriv_y_iff hsm hd_obj hd_eq hd_ineq lam0 lam μ β,
    toSVFSmoothLagFDeriv_u_iff hsm hr hrho hd_obj hd_eq hd_ineq lam0 lam μ β,
    toSVFSmoothLagFDeriv_s_iff hr hrho hd_obj hd_eq hd_ineq lam0 lam μ β]
  tauto

/-- **Theorem 4.2**: Any accumulation point of stationary points of
`(SVF_{r, \rho})` with bounded multipliers `(λ_0, λ, μ, β)` as `r → 0`, `ρ → \bar{ρ} > 0`
is a C-stationary point of `(SVF)`. -/
theorem isCStationarySVF_of_tendsto_isSVFSmoothStationary {P : BilevelProgram d l m}
    (hF_diff : ContDiff ℝ 1 P.upperObj) (hsm : P.IsLowerSmooth)
    {ι : Type*} {lF : Filter ι} [lF.NeBot] {r rho : ι → ℝ} {q : ι → SVFPoint d l m}
    {lam0 : ι → ℝ} {lam : ι → Fin m → ℝ} {μ : ι → EuclideanSpace ℝ (Fin l)}
    {β : ι → Fin m → ℝ} {rhoBar : ℝ} {qBar : SVFPoint d l m}
    (hr_pos : ∀ᶠ k in lF, 0 < r k) (hrho_pos : ∀ᶠ k in lF, 0 < rho k)
    (hr_lim : Tendsto r lF (𝓝 0)) (hrho_lim : Tendsto rho lF (𝓝 rhoBar)) (hrhoBar : 0 < rhoBar)
    (hq_lim : Tendsto q lF (𝓝 qBar))
    (hstat : ∀ᶠ k in lF, P.IsSVFSmoothStationary (r k) (rho k) (q k).1 (q k).2.1 (q k).2.2.1
      (q k).2.2.2 (lam0 k) (lam k) (μ k) (β k))
    (hlam0_bd : ∃ M : ℝ, ∀ᶠ k in lF, |lam0 k| ≤ M)
    (hlam_bd : ∃ M : ℝ, ∀ᶠ k in lF, ∀ i, |lam k i| ≤ M)
    (hmu_bd : ∃ M : ℝ, ∀ᶠ k in lF, ‖μ k‖ ≤ M)
    (hbeta_bd : ∃ M : ℝ, ∀ᶠ k in lF, ∀ i, |β k i| ≤ M) :
    P.IsCStationarySVF qBar.1 qBar.2.1 qBar.2.2.1 qBar.2.2.2 := by
  classical
  let uF : Ultrafilter ι := Ultrafilter.of lF
  have hu_le : (uF : Filter ι) ≤ lF := Ultrafilter.of_le lF
  have hfeaBar : P.IsSVFFeasible qBar.1 qBar.2.1 qBar.2.2.1 qBar.2.2.2 :=
    P.isSVFFeasible_of_tendsto_isSVFSmoothFeasible hsm
      hr_lim hrho_lim hrhoBar hq_lim (hstat.mono fun _ hk ↦ hk.1)
  obtain ⟨M0, hM0⟩ := hlam0_bd
  obtain ⟨Mlam, hMlam⟩ := hlam_bd
  obtain ⟨Mmu, hMmu⟩ := hmu_bd
  obtain ⟨Mbeta, hMbeta⟩ := hbeta_bd
  obtain ⟨lam0Bar, hlam0_lim⟩ := exists_tendsto_of_eventually_abs_le uF (hM0.filter_mono hu_le)
  have hlam_i_lim : ∀ i : Fin m, ∃ li : ℝ, Tendsto (fun k ↦ lam k i) uF (𝓝 li) := fun i ↦
    exists_tendsto_of_eventually_abs_le uF ((hMlam.filter_mono hu_le).mono fun _ hk ↦ hk i)
  choose lamBar hlam_lim using hlam_i_lim
  obtain ⟨muBar, hmu_lim⟩ := exists_tendsto_of_eventually_norm_le uF (hMmu.filter_mono hu_le)
  have hbeta_i_lim : ∀ i : Fin m, ∃ bi : ℝ, Tendsto (fun k ↦ β k i) uF (𝓝 bi) := fun i ↦
    exists_tendsto_of_eventually_abs_le uF ((hMbeta.filter_mono hu_le).mono fun _ hk ↦ hk i)
  choose betaBar hbeta_lim using hbeta_i_lim
  have hr_u : Tendsto r uF (𝓝 0) := hr_lim.mono_left hu_le
  have hrho_u : Tendsto rho uF (𝓝 rhoBar) := hrho_lim.mono_left hu_le
  have hq_u : Tendsto q uF (𝓝 qBar) := hq_lim.mono_left hu_le
  have hstat_u : ∀ᶠ k in uF, P.IsSVFSmoothStationary (r k) (rho k) (q k).1 (q k).2.1 (q k).2.2.1
      (q k).2.2.2 (lam0 k) (lam k) (μ k) (β k) := hstat.filter_mono hu_le
  have hr_pos_u : ∀ᶠ k in uF, 0 < r k := hr_pos.filter_mono hu_le
  have hrho_pos_u : ∀ᶠ k in uF, 0 < rho k := hrho_pos.filter_mono hu_le
  have hx_lim : Tendsto (fun k ↦ (q k).1) uF (𝓝 qBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hq_u
  have hy_lim : Tendsto (fun k ↦ (q k).2.1) uF (𝓝 qBar.2.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq_u)
  have hu_lim : Tendsto (fun k ↦ (q k).2.2.1) uF (𝓝 qBar.2.2.1) :=
    continuous_fst.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq_u))
  have hs_lim : Tendsto (fun k ↦ (q k).2.2.2) uF (𝓝 qBar.2.2.2) :=
    continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq_u))
  have hlam0_nn : 0 ≤ lam0Bar := ge_of_tendsto hlam0_lim (hstat_u.mono fun _ hk ↦ hk.2.1)
  have hlam_nn : ∀ i, 0 ≤ lamBar i := fun i ↦ ge_of_tendsto (hlam_lim i)
    (hstat_u.mono fun _ hk ↦ hk.2.2.1 i)
  have hf_cont : Continuous P.lowerObj := hsm.1.continuous
  have hg_cont : ∀ i, Continuous (P.lowerCon i) := fun i ↦ (hsm.2.1 i).continuous
  have hcompl0 :
      lam0Bar * (P.lowerObj (qBar.1, qBar.2.1) - P.lowerObj (qBar.1, qBar.2.2.1)) = 0 := by
    have hlim := hlam0_lim.mul ((hf_cont.continuousAt.tendsto.comp (hx_lim.prodMk_nhds hy_lim)).sub
      (hf_cont.continuousAt.tendsto.comp (hx_lim.prodMk_nhds hu_lim)))
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (hstat_u.mono fun _ hk ↦ hk.2.2.2.1.symm))
  have hlam_eq_0 : ∀ i, i ∉ P.activeSet qBar.1 qBar.2.1 → lamBar i = 0 := fun i hi ↦ by
    rw [mem_activeSet_iff] at hi
    have hlt : P.lowerCon i (qBar.1, qBar.2.1) < 0 := lt_of_le_of_ne (hfeaBar.2.2.2 i) hi
    have hcon_lim : Tendsto (fun k ↦ P.lowerCon i ((q k).1, (q k).2.1)) uF
        (𝓝 (P.lowerCon i (qBar.1, qBar.2.1))) :=
      (hg_cont i).continuousAt.tendsto.comp (hx_lim.prodMk_nhds hy_lim)
    have hev0 : ∀ᶠ k in uF, lam k i = 0 := by
      filter_upwards [hstat_u, hcon_lim.eventually (Iio_mem_nhds hlt)] with k hk hneg
      exact (mul_eq_zero.1 (hk.2.2.2.2.1 i)).resolve_right hneg.ne
    exact tendsto_nhds_unique (hlam_lim i)
      (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  have hz_lim : ∀ i, Tendsto
      (fun k ↦ P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k)) uF
      (𝓝 (P.sbalSlack i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar)) := fun i ↦
    P.tendsto_sbalSlack_uF i (hg_cont i) hx_lim hu_lim hs_lim hr_u hrho_u
  have hkap_lim : ∀ i, Tendsto
      (fun k ↦ P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k)) uF
      (𝓝 (P.sbalKappa i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar)) := fun i ↦
    P.tendsto_sbalKappa_uF i (hg_cont i) hx_lim hu_lim hs_lim hr_u hrho_u
  have hz_eq_neg_g : ∀ i, P.sbalSlack i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar =
      -P.lowerCon i (qBar.1, qBar.2.2.1) := fun i ↦ by
    have hcon := (hg_cont i).continuousAt.tendsto.comp (hx_lim.prodMk_nhds hu_lim)
    have hev : ∀ᶠ k in uF, P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) +
        P.lowerCon i ((q k).1, (q k).2.2.1) = 0 := hstat_u.mono fun _ hk ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hk.1.2.1.2
      simpa using this
    have h0 := tendsto_nhds_unique ((hz_lim i).add hcon)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    linarith
  have hkap_eq : ∀ i, P.sbalKappa i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar / rhoBar =
      qBar.2.2.2 i := fun i ↦ by
    refine (P.sbalKappa_div_rho_of_r_zero i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) rhoBar hrhoBar).1 ?_
    linarith [hz_eq_neg_g i]
  have hkap_div_lim : ∀ i, Tendsto
      (fun k ↦ P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) / rho k) uF
      (𝓝 (qBar.2.2.2 i)) := fun i ↦ by
    have h0 := (hkap_lim i).div hrho_u hrhoBar.ne'
    rw [hkap_eq i] at h0; exact h0
  have hgy_lim : ∀ i, Tendsto (fun k ↦ P.lowerConGradY i (q k).1 (q k).2.2.1) uF
      (𝓝 (P.lowerConGradY i qBar.1 qBar.2.2.1)) := fun i ↦
    ((continuous_grad₂_pair' (hsm.2.1 i)).tendsto _).comp (hx_lim.prodMk_nhds hu_lim)
  have hprod_eq0 : ∀ i, ∀ᶠ k in uF,
      P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) *
        ⟪P.lowerConGradY i (q k).1 (q k).2.2.1, μ k⟫_ℝ -
      rho k * β k i * P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) = 0 :=
    fun i ↦ by
      filter_upwards [hr_pos_u, hrho_pos_u, hstat_u] with k hrk hrhok hk
      have hpos : 0 < P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) +
          P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) :=
        add_pos (P.sbalSlack_pos i _ _ _ _ _ hrk hrhok) (P.sbalKappa_pos i _ _ _ _ _ hrk hrhok)
      have heq := hk.2.2.2.2.2.2.2.2 i
      have hdiv := congrArg (· * (P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) +
        P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k))) heq
      dsimp only at hdiv
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne', zero_mul] at hdiv
      exact hdiv
  have hbeta_is0 : ∀ i ∈ P.indexIs qBar.1 qBar.2.2.1 qBar.2.2.2, betaBar i = 0 := fun i hi ↦ by
    rw [mem_indexIs_iff] at hi
    have hz_pos : 0 < P.sbalSlack i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar := by
      rw [hz_eq_neg_g i]; exact neg_pos.2 hi.1
    have hk_0 : P.sbalKappa i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar = 0 := by
      have hdiv := hkap_eq i
      rw [hi.2, div_eq_zero_iff] at hdiv
      simpa [hi.2] using hdiv.resolve_right hrhoBar.ne'
    have hlim_all := ((hkap_lim i).mul ((hgy_lim i).inner hmu_lim)).sub
      (((hrho_u.mul (hbeta_lim i)).mul (hz_lim i)))
    have h0 := tendsto_nhds_unique hlim_all (tendsto_const_nhds.congr'
      ((hprod_eq0 i).mono fun _ h ↦ h.symm))
    rw [hk_0, zero_mul, zero_sub, neg_eq_zero] at h0
    rcases mul_eq_zero.1 h0 with hrb | hz0
    · exact (mul_eq_zero.1 hrb).resolve_left hrhoBar.ne'
    · exact False.elim (hz_pos.ne' hz0)
  have hmu_ig0 : ∀ i ∈ P.indexIg qBar.1 qBar.2.2.1 qBar.2.2.2,
      ⟪P.lowerConGradY i qBar.1 qBar.2.2.1, muBar⟫_ℝ = 0 := fun i hi ↦ by
    rw [mem_indexIg_iff] at hi
    have hz_0 : P.sbalSlack i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar = 0 := by
      rw [hz_eq_neg_g i, hi.1, neg_zero]
    have hk_pos : 0 < P.sbalKappa i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar := by
      rw [← mul_div_cancel₀ (P.sbalKappa i qBar.1 qBar.2.2.1 (qBar.2.2.2 i) 0 rhoBar) hrhoBar.ne',
        hkap_eq i]
      exact mul_pos hrhoBar hi.2
    have hlim_all := ((hkap_lim i).mul ((hgy_lim i).inner hmu_lim)).sub
      (((hrho_u.mul (hbeta_lim i)).mul (hz_lim i)))
    have h0 := tendsto_nhds_unique hlim_all (tendsto_const_nhds.congr'
      ((hprod_eq0 i).mono fun _ h ↦ h.symm))
    rw [hz_0, mul_zero, sub_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left hk_pos.ne'
  have hsign_i0 : ∀ i ∈ P.indexI0 qBar.1 qBar.2.2.1 qBar.2.2.2,
      0 ≤ betaBar i * ⟪P.lowerConGradY i qBar.1 qBar.2.2.1, muBar⟫_ℝ := fun i _ ↦ by
    have hlim : Tendsto (fun k ↦ β k i * ⟪P.lowerConGradY i (q k).1 (q k).2.2.1, μ k⟫_ℝ) uF
        (𝓝 (betaBar i * ⟪P.lowerConGradY i qBar.1 qBar.2.2.1, muBar⟫_ℝ)) :=
      (hbeta_lim i).mul ((hgy_lim i).inner hmu_lim)
    refine ge_of_tendsto hlim ?_
    filter_upwards [hr_pos_u, hrho_pos_u, hstat_u] with k hrk hrhok hk
    have hz_pos := P.sbalSlack_pos i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) hrk hrhok
    have hk_pos := P.sbalKappa_pos i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) hrk hrhok
    have heq := hk.2.2.2.2.2.2.2.2 i
    have hsum_pos : 0 < P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) +
        P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) := add_pos hz_pos hk_pos
    have hrel : P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) *
        ⟪P.lowerConGradY i (q k).1 (q k).2.2.1, μ k⟫_ℝ =
        rho k * β k i * P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) := by
      have hdiv := congrArg (· * (P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) +
        P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k))) heq
      dsimp only at hdiv
      rw [sub_mul, div_mul_cancel₀ _ hsum_pos.ne', div_mul_cancel₀ _ hsum_pos.ne', zero_mul] at hdiv
      linarith
    have hmul : P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) *
        (β k i * ⟪P.lowerConGradY i (q k).1 (q k).2.2.1, μ k⟫_ℝ) =
        rho k * P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) * (β k i) ^ 2 := by
      calc _ = β k i * (P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) *
            ⟪P.lowerConGradY i (q k).1 (q k).2.2.1, μ k⟫_ℝ) := by ring
        _ = β k i * (rho k * β k i *
            P.sbalSlack i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k)) := by rw [hrel]
        _ = _ := by ring
    have hnonneg : 0 ≤ P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) *
        (β k i * ⟪P.lowerConGradY i (q k).1 (q k).2.2.1, μ k⟫_ℝ) := by
      rw [hmul]; exact mul_nonneg (mul_nonneg hrhok.le hz_pos.le) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hnonneg hk_pos
  have heq_x_ev : ∀ᶠ k in uF,
      P.upperGradX (q k).1 (q k).2.1 +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' (q k).2.2.1) (q k).1) (μ k) +
      ∑ i, (P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) / rho k) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' (q k).2.2.1) (q k).1)
          (μ k) +
      ∑ i, β k i • P.lowerConGradX i (q k).1 (q k).2.2.1 +
      lam0 k • (P.lowerGradX (q k).1 (q k).2.1 - P.lowerGradX (q k).1 (q k).2.2.1) +
      ∑ i, lam k i • P.lowerConGradX i (q k).1 (q k).2.1 = 0 := by
    filter_upwards [hr_pos_u, hrho_pos_u, hstat_u] with k hrk hrhok hk
    exact P.sbal_stat_x_rewrite hsm hrk hrhok _ _ _ _ _ _ _ _ hk
  have heq_u_ev : ∀ᶠ k in uF,
      -(lam0 k • P.lowerGradY (q k).1 (q k).2.2.1) +
      ∑ i, β k i • P.lowerConGradY i (q k).1 (q k).2.2.1 +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY (q k).1 u') (q k).2.2.1) (μ k) +
      ∑ i, (P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) / rho k) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerConGradY i (q k).1 u') (q k).2.2.1)
          (μ k) = 0 := by
    filter_upwards [hr_pos_u, hrho_pos_u, hstat_u] with k hrk hrhok hk
    exact P.sbal_stat_u_rewrite hsm hrk hrhok _ _ _ _ _ _ _ _ hk
  have hadj_x_cont : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)) ×
      EuclideanSpace ℝ (Fin l) ↦ ContinuousLinearMap.adjoint p.1 p.2) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
      (F := EuclideanSpace ℝ (Fin l))).continuous.comp continuous_fst).clm_apply continuous_snd
  have hadj_u_cont : Continuous (fun p : (EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l)) ×
      EuclideanSpace ℝ (Fin l) ↦ ContinuousLinearMap.adjoint p.1 p.2) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin l))
      (F := EuclideanSpace ℝ (Fin l))).continuous.comp continuous_fst).clm_apply continuous_snd
  have hFx_lim := ((continuous_grad₁_pair hF_diff).tendsto _).comp (hx_lim.prodMk_nhds hy_lim)
  have hFy_lim := ((continuous_grad₂_pair' hF_diff).tendsto _).comp (hx_lim.prodMk_nhds hy_lim)
  have hfx_lim := ((continuous_grad₁_pair hsm.1).tendsto _).comp (hx_lim.prodMk_nhds hy_lim)
  have hfxu_lim := ((continuous_grad₁_pair hsm.1).tendsto _).comp (hx_lim.prodMk_nhds hu_lim)
  have hfy_lim := ((continuous_grad₂_pair' hsm.1).tendsto _).comp (hx_lim.prodMk_nhds hy_lim)
  have hfyu_lim := ((continuous_grad₂_pair' hsm.1).tendsto _).comp (hx_lim.prodMk_nhds hu_lim)
  have hgx_lim : ∀ i, Tendsto (fun k ↦ P.lowerConGradX i (q k).1 (q k).2.1) uF
      (𝓝 (P.lowerConGradX i qBar.1 qBar.2.1)) := fun i ↦
    ((continuous_grad₁_pair (hsm.2.1 i)).tendsto _).comp (hx_lim.prodMk_nhds hy_lim)
  have hgxu_lim : ∀ i, Tendsto (fun k ↦ P.lowerConGradX i (q k).1 (q k).2.2.1) uF
      (𝓝 (P.lowerConGradX i qBar.1 qBar.2.2.1)) := fun i ↦
    ((continuous_grad₁_pair (hsm.2.1 i)).tendsto _).comp (hx_lim.prodMk_nhds hu_lim)
  have hgyy_lim : ∀ i, Tendsto (fun k ↦ P.lowerConGradY i (q k).1 (q k).2.1) uF
      (𝓝 (P.lowerConGradY i qBar.1 qBar.2.1)) := fun i ↦
    ((continuous_grad₂_pair' (hsm.2.1 i)).tendsto _).comp (hx_lim.prodMk_nhds hy_lim)
  have hadj_x0_lim : Tendsto (fun k ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ (fun x' ↦ P.lowerGradY x' (q k).2.2.1) (q k).1) (μ k)) uF
      (𝓝 (ContinuousLinearMap.adjoint
        (fderiv ℝ (fun x' ↦ P.lowerGradY x' qBar.2.2.1) qBar.1) muBar)) :=
    (hadj_x_cont.tendsto _).comp
      ((((P.continuous_fderiv_lowerGradY_x hsm).tendsto _).comp
        (hx_lim.prodMk_nhds hu_lim)).prodMk_nhds hmu_lim)
  have hadj_xi_lim : ∀ i : Fin m, Tendsto (fun k ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' (q k).2.2.1) (q k).1) (μ k)) uF
      (𝓝 (ContinuousLinearMap.adjoint
        (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' qBar.2.2.1) qBar.1) muBar)) := fun i ↦
    (hadj_x_cont.tendsto _).comp
      ((((P.continuous_fderiv_gradY_x hsm i).tendsto _).comp
        (hx_lim.prodMk_nhds hu_lim)).prodMk_nhds hmu_lim)
  have hadj_u0_lim : Tendsto (fun k ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ (fun u' ↦ P.lowerGradY (q k).1 u') (q k).2.2.1) (μ k)) uF
      (𝓝 (ContinuousLinearMap.adjoint
        (fderiv ℝ (fun u' ↦ P.lowerGradY qBar.1 u') qBar.2.2.1) muBar)) :=
    (hadj_u_cont.tendsto _).comp
      ((((P.continuous_fderiv_lowerGradY_u hsm).tendsto _).comp
        (hx_lim.prodMk_nhds hu_lim)).prodMk_nhds hmu_lim)
  have hadj_ui_lim : ∀ i : Fin m, Tendsto (fun k ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ (fun u' ↦ P.lowerConGradY i (q k).1 u') (q k).2.2.1) (μ k)) uF
      (𝓝 (ContinuousLinearMap.adjoint
        (fderiv ℝ (fun u' ↦ P.lowerConGradY i qBar.1 u') qBar.2.2.1) muBar)) := fun i ↦
    (hadj_u_cont.tendsto _).comp
      ((((P.continuous_fderiv_gradY_u hsm i).tendsto _).comp
        (hx_lim.prodMk_nhds hu_lim)).prodMk_nhds hmu_lim)
  have hstat_x_lim : Tendsto (fun k ↦
      P.upperGradX (q k).1 (q k).2.1 +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' (q k).2.2.1) (q k).1) (μ k) +
      ∑ i, (P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) / rho k) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' (q k).2.2.1) (q k).1)
          (μ k) +
      ∑ i, β k i • P.lowerConGradX i (q k).1 (q k).2.2.1 +
      lam0 k • (P.lowerGradX (q k).1 (q k).2.1 - P.lowerGradX (q k).1 (q k).2.2.1) +
      ∑ i, lam k i • P.lowerConGradX i (q k).1 (q k).2.1) uF
      (𝓝 (P.upperGradX qBar.1 qBar.2.1 +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' qBar.2.2.1) qBar.1) muBar +
        ∑ i, qBar.2.2.2 i • ContinuousLinearMap.adjoint
          (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' qBar.2.2.1) qBar.1) muBar +
        ∑ i, betaBar i • P.lowerConGradX i qBar.1 qBar.2.2.1 +
        lam0Bar • (P.lowerGradX qBar.1 qBar.2.1 - P.lowerGradX qBar.1 qBar.2.2.1) +
        ∑ i, lamBar i • P.lowerConGradX i qBar.1 qBar.2.1)) :=
    ((((hFx_lim.add hadj_x0_lim).add
      (tendsto_finset_sum_uF Finset.univ fun i _ ↦ (hkap_div_lim i).smul (hadj_xi_lim i))).add
      (tendsto_finset_sum_uF Finset.univ fun i _ ↦ (hbeta_lim i).smul (hgxu_lim i))).add
      (hlam0_lim.smul (hfx_lim.sub hfxu_lim))).add
      (tendsto_finset_sum_uF Finset.univ fun i _ ↦ (hlam_lim i).smul (hgx_lim i))
  have heq_x_0 : P.upperGradX qBar.1 qBar.2.1 +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' qBar.2.2.1) qBar.1) muBar +
      ∑ i, qBar.2.2.2 i • ContinuousLinearMap.adjoint
        (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' qBar.2.2.1) qBar.1) muBar +
      ∑ i, betaBar i • P.lowerConGradX i qBar.1 qBar.2.2.1 +
      lam0Bar • (P.lowerGradX qBar.1 qBar.2.1 - P.lowerGradX qBar.1 qBar.2.2.1) +
      ∑ i, lamBar i • P.lowerConGradX i qBar.1 qBar.2.1 = 0 :=
    tendsto_nhds_unique hstat_x_lim (tendsto_const_nhds.congr' (heq_x_ev.mono fun _ h ↦ h.symm))
  have hstat_y_lim : Tendsto (fun k ↦ P.upperGradY (q k).1 (q k).2.1 +
      lam0 k • P.lowerGradY (q k).1 (q k).2.1 +
      ∑ i, lam k i • P.lowerConGradY i (q k).1 (q k).2.1) uF
      (𝓝 (P.upperGradY qBar.1 qBar.2.1 + lam0Bar • P.lowerGradY qBar.1 qBar.2.1 +
        ∑ i, lamBar i • P.lowerConGradY i qBar.1 qBar.2.1)) :=
    (hFy_lim.add (hlam0_lim.smul hfy_lim)).add
      (tendsto_finset_sum_uF Finset.univ fun i _ ↦ (hlam_lim i).smul (hgyy_lim i))
  have heq_y_0 : P.upperGradY qBar.1 qBar.2.1 + lam0Bar • P.lowerGradY qBar.1 qBar.2.1 +
      ∑ i, lamBar i • P.lowerConGradY i qBar.1 qBar.2.1 = 0 :=
    tendsto_nhds_unique hstat_y_lim (tendsto_const_nhds.congr'
      (hstat_u.mono fun _ hk ↦ hk.2.2.2.2.2.2.1.symm))
  have hstat_u_lim : Tendsto (fun k ↦
      -(lam0 k • P.lowerGradY (q k).1 (q k).2.2.1) +
      ∑ i, β k i • P.lowerConGradY i (q k).1 (q k).2.2.1 +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY (q k).1 u') (q k).2.2.1) (μ k) +
      ∑ i, (P.sbalKappa i (q k).1 (q k).2.2.1 ((q k).2.2.2 i) (r k) (rho k) / rho k) •
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerConGradY i (q k).1 u') (q k).2.2.1)
          (μ k)) uF
      (𝓝 (-(lam0Bar • P.lowerGradY qBar.1 qBar.2.2.1) +
        ∑ i, betaBar i • P.lowerConGradY i qBar.1 qBar.2.2.1 +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY qBar.1 u') qBar.2.2.1) muBar +
        ∑ i, qBar.2.2.2 i • ContinuousLinearMap.adjoint
          (fderiv ℝ (fun u' ↦ P.lowerConGradY i qBar.1 u') qBar.2.2.1) muBar)) :=
    (((hlam0_lim.smul hfyu_lim).neg.add
      (tendsto_finset_sum_uF Finset.univ fun i _ ↦ (hbeta_lim i).smul (hgy_lim i))).add
      hadj_u0_lim).add
      (tendsto_finset_sum_uF Finset.univ fun i _ ↦ (hkap_div_lim i).smul (hadj_ui_lim i))
  have heq_u_0 : -(lam0Bar • P.lowerGradY qBar.1 qBar.2.2.1) +
      ∑ i, betaBar i • P.lowerConGradY i qBar.1 qBar.2.2.1 +
      ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY qBar.1 u') qBar.2.2.1) muBar +
      ∑ i, qBar.2.2.2 i • ContinuousLinearMap.adjoint
        (fderiv ℝ (fun u' ↦ P.lowerConGradY i qBar.1 u') qBar.2.2.1) muBar = 0 :=
    tendsto_nhds_unique hstat_u_lim (tendsto_const_nhds.congr' (heq_u_ev.mono fun _ h ↦ h.symm))
  have hbeta_eq0 : ∀ i, i ∉ P.activeSet qBar.1 qBar.2.2.1 → betaBar i = 0 := fun i hi ↦
    hbeta_is0 i <| (mem_indexIs_iff ..).2 <| by
      have hlt := lt_of_le_of_ne (hfeaBar.2.2.1 i).2.1 ((mem_activeSet_iff ..).not.1 hi)
      exact ⟨hlt, (mul_eq_zero.1 (hfeaBar.2.2.1 i).2.2).resolve_right hlt.ne⟩
  have hsum_lam_x : ∑ i ∈ P.activeSet qBar.1 qBar.2.1,
      lamBar i • P.lowerConGradX i qBar.1 qBar.2.1 =
      ∑ i, lamBar i • P.lowerConGradX i qBar.1 qBar.2.1 :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hlam_eq_0 i hi, zero_smul]
  have hsum_lam_y : ∑ i ∈ P.activeSet qBar.1 qBar.2.1,
      lamBar i • P.lowerConGradY i qBar.1 qBar.2.1 =
      ∑ i, lamBar i • P.lowerConGradY i qBar.1 qBar.2.1 :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hlam_eq_0 i hi, zero_smul]
  have hsum_beta_x : ∑ i ∈ P.activeSet qBar.1 qBar.2.2.1,
      betaBar i • P.lowerConGradX i qBar.1 qBar.2.2.1 =
      ∑ i, betaBar i • P.lowerConGradX i qBar.1 qBar.2.2.1 :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hbeta_eq0 i hi, zero_smul]
  have hsum_beta_y : ∑ i ∈ P.activeSet qBar.1 qBar.2.2.1,
      betaBar i • P.lowerConGradY i qBar.1 qBar.2.2.1 =
      ∑ i, betaBar i • P.lowerConGradY i qBar.1 qBar.2.2.1 :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hbeta_eq0 i hi, zero_smul]
  refine ⟨lam0Bar, lamBar, muBar, betaBar, ⟨hfeaBar, hlam0_nn, hlam_nn, hcompl0, ?_, ?_, ?_,
    hbeta_is0, hmu_ig0⟩, hsign_i0⟩
  · have hkktX : P.kktJacXAdjoint qBar.1 qBar.2.2.1 qBar.2.2.2 muBar =
        ContinuousLinearMap.adjoint (fderiv ℝ (fun x' ↦ P.lowerGradY x' qBar.2.2.1) qBar.1) muBar +
          ∑ i, qBar.2.2.2 i • ContinuousLinearMap.adjoint
            (fderiv ℝ (fun x' ↦ P.lowerConGradY i x' qBar.2.2.1) qBar.1) muBar := by
      simpa [kktJacXAdjoint_def, kktMapY_def] using
        P.adjoint_kktMapY_x_eq hsm qBar.1 qBar.2.2.1 qBar.2.2.2 muBar
    rw [hkktX, hsum_lam_x, hsum_beta_x, ← heq_x_0]; abel
  · rw [hsum_lam_y]; exact heq_y_0
  · have hkktU : P.kktJacUAdjoint qBar.1 qBar.2.2.1 qBar.2.2.2 muBar =
        ContinuousLinearMap.adjoint (fderiv ℝ (fun u' ↦ P.lowerGradY qBar.1 u') qBar.2.2.1) muBar +
          ∑ i, qBar.2.2.2 i • ContinuousLinearMap.adjoint
            (fderiv ℝ (fun u' ↦ P.lowerConGradY i qBar.1 u') qBar.2.2.1) muBar := by
      simpa [kktJacUAdjoint_def, kktMapY_def] using
        P.adjoint_kktMapY_u_eq hsm qBar.1 qBar.2.2.1 qBar.2.2.2 muBar
    rw [hkktU, hsum_beta_y, ← add_assoc]; exact heq_u_0

end BilevelProgram

end Papers.arxiv_2510_16818
