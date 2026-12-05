module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19716.WeightedMetric
public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.WeightedNorm

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Convex.WeightedInverse
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Global `M`-Curvature, Spectral Characterizations, and Condition Numbers

Formalizes global `M`-strong convexity (`\label{assumption:44}`, `\label{ass:1}`), global
`M`-Lipschitz gradients (`\label{assumption:55}`, `\label{ass:2}`), spectral characterizations of
the preconditioned Hessian `Pᵀ ∇²F(w) P` (`\label{lemma:bound}`, `\label{rmk:condNum}`),
`Matrix.l2CondNumber` bounds, the negative-quadratic counterexample, and a `Fin 2` witness in
`namespace Papers.«arxiv-2511.19716»`, proved under standard Lean axioms.

## Main declarations

- `IsMStronglyConvex`, `isMStronglyConvex_one_iff`, `IsMStronglyConvex.existsUnique_isMinOn_univ`,
  `IsMStronglyConvex.minimizer`, `IsMStronglyConvex.minVal`,
  `IsMStronglyConvex.two_mul_sub_minVal_le_weightedNorm_inv_grad_sq`.
- `HasMLipschitzGrad`, `hasMLipschitzGrad_one_iff`, `HasMLipschitzGrad.apply_le_quadratic_upper`,
  `IsMStronglyConvex.le_of_hasMLipschitzGrad`.
- `precondHessian`, `isMStronglyConvex_iff_eigenvalues_ge`,
  `hasMLipschitzGrad_iff_abs_eigenvalues_le`, `hasMLipschitzGrad_iff_eigenvalues_le_of_convexOn`,
  `l2CondNumber_precondHessian_le`, `l2CondNumber_hessianMatrix_le`,
  `not_hasMLipschitzGrad_neg_quad_counterexample`, `anisotropic_quadratic_global_witness_fin_two`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{assumption:44}`, `\label{ass:1}` (lines 224–232, 1130–1138, 1205–1218):
  `IsMStronglyConvex`, `IsMStronglyConvex.minimizer`, `IsMStronglyConvex.minVal`,
  `IsMStronglyConvex.two_mul_sub_minVal_le_weightedNorm_inv_grad_sq`.
- `\label{assumption:55}`, `\label{ass:2}` (lines 234–241, 1140–1145, 1254–1259):
  `HasMLipschitzGrad`, `HasMLipschitzGrad.apply_le_quadratic_upper`.
- `\label{lemma:bound}`, `\label{rmk:condNum}` (lines 246–254, 1147–1149, 1222–1250):
  `precondHessian`, `isMStronglyConvex_iff_eigenvalues_ge`,
  `hasMLipschitzGrad_iff_abs_eigenvalues_le`, `hasMLipschitzGrad_iff_eigenvalues_le_of_convexOn`,
  `l2CondNumber_precondHessian_le`, `l2CondNumber_hessianMatrix_le`.

## Formalization notes

- `\label{lemma:bound}` (i) and `\label{rmk:condNum}`: for general `C²` functions, one-sided
  `λ_i(Pᵀ ∇²F(w) P) ≤ L` does not imply `HasMLipschitzGrad M L F` (`F(w) = -‖w‖²` gives
  `not_hasMLipschitzGrad_neg_quad_counterexample`). General equivalence uses `|λ_i| ≤ L`
  (`hasMLipschitzGrad_iff_abs_eigenvalues_le`); one-sided `λ_i ≤ L` holds under convexity
  (`hasMLipschitzGrad_iff_eigenvalues_le_of_convexOn`).
-/

public section

namespace Papers.arxiv_2511_19716

open InnerProductSpace Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Global `M`-Strong Convexity and `M`-Lipschitz Gradients -/

section GlobalCurvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Global `M`-strong convexity of `F : EuclideanSpace ℝ ι → ℝ` with parameter `c > 0`. -/
def IsMStronglyConvex (M : Matrix ι ι ℝ) (c : ℝ) (F : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < c ∧ Differentiable ℝ F ∧ ∀ w w_bar : EuclideanSpace ℝ ι,
    F w + ⟪gradient F w, w_bar - w⟫_ℝ + (1 / 2) * c * Matrix.weightedNorm M (w_bar - w) ^ 2 ≤
      F w_bar

/-- Definitional expansion of `IsMStronglyConvex`. -/
theorem isMStronglyConvex_def (M : Matrix ι ι ℝ) (c : ℝ) (F : EuclideanSpace ℝ ι → ℝ) :
    IsMStronglyConvex M c F = (0 < c ∧ Differentiable ℝ F ∧ ∀ w w_bar : EuclideanSpace ℝ ι,
      F w + ⟪gradient F w, w_bar - w⟫_ℝ +
        (1 / 2) * c * Matrix.weightedNorm M (w_bar - w) ^ 2 ≤ F w_bar) := by rfl

/-- Characterization of `IsMStronglyConvex`. -/
@[grind =] theorem isMStronglyConvex_iff {M : Matrix ι ι ℝ} {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ} :
    IsMStronglyConvex M c F ↔ 0 < c ∧ Differentiable ℝ F ∧ ∀ w w_bar : EuclideanSpace ℝ ι,
      F w + ⟪gradient F w, w_bar - w⟫_ℝ +
        (1 / 2) * c * Matrix.weightedNorm M (w_bar - w) ^ 2 ≤ F w_bar := by
  rw [isMStronglyConvex_def]

/-- Strict positivity of the `M`-strong convexity modulus `c`. -/
theorem IsMStronglyConvex.pos {M : Matrix ι ι ℝ} {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hc : IsMStronglyConvex M c F) : 0 < c := hc.1

/-- Global differentiability of an `M`-strongly convex function. -/
theorem IsMStronglyConvex.differentiable {M : Matrix ι ι ℝ} {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hc : IsMStronglyConvex M c F) : Differentiable ℝ F := hc.2.1

/-- First-order quadratic lower bound for an `M`-strongly convex function. -/
theorem IsMStronglyConvex.le_of_sub {M : Matrix ι ι ℝ} {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hc : IsMStronglyConvex M c F) (w w_bar : EuclideanSpace ℝ ι) :
    F w + ⟪gradient F w, w_bar - w⟫_ℝ +
      (1 / 2) * c * Matrix.weightedNorm M (w_bar - w) ^ 2 ≤ F w_bar := hc.2.2 w w_bar

/-- Euclidean (`M = 1`) characterization of `IsMStronglyConvex`. -/
theorem isMStronglyConvex_one_iff {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ} :
    IsMStronglyConvex (1 : Matrix ι ι ℝ) c F ↔ 0 < c ∧ Differentiable ℝ F ∧
      ∀ w w_bar : EuclideanSpace ℝ ι,
        F w + ⟪gradient F w, w_bar - w⟫_ℝ + (1 / 2) * c * ‖w_bar - w‖ ^ 2 ≤ F w_bar := by
  simp only [isMStronglyConvex_iff, Matrix.weightedNorm_one]

private lemma isMStronglyConvex_one_iff_strongConvexOn {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ} :
    IsMStronglyConvex (1 : Matrix ι ι ℝ) c F ↔
      0 < c ∧ Differentiable ℝ F ∧ StrongConvexOn univ c F := by
  rw [isMStronglyConvex_one_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hF ↦ ?_
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_tangent_le_of_hasGradientAt
    convex_univ fun x _ ↦ (hF x).hasGradientAt]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun w ↦ forall_congr' fun w_bar ↦ ?_
  rw [show (1 / 2 : ℝ) * c = c / 2 by ring]

private lemma isUnit_of_inv_eq_mul_transpose {M P : Matrix ι ι ℝ} (hM : M.PosDef)
    (hP : M⁻¹ = P * Pᵀ) : IsUnit P := by
  have hdet : M⁻¹.det ≠ 0 := hM.inv.det_pos.ne'
  rw [hP, Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (Matrix.isUnit_iff_isUnit_det P).mpr
    (isUnit_iff_ne_zero.mpr fun h0 ↦ hdet (by rw [h0, zero_mul]))

private lemma toEuclideanLin_inv_cancel {M P : Matrix ι ι ℝ} (hM : M.PosDef)
    (hP : M⁻¹ = P * Pᵀ) (w : EuclideanSpace ℝ ι) :
    P.toEuclideanLin (P⁻¹.toEuclideanLin w) = w := by
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv P
    ((Matrix.isUnit_iff_isUnit_det P).mp (isUnit_of_inv_eq_mul_transpose hM hP)),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inv_toEuclideanLin_cancel {M P : Matrix ι ι ℝ} (hM : M.PosDef)
    (hP : M⁻¹ = P * Pᵀ) (z : EuclideanSpace ℝ ι) :
    P⁻¹.toEuclideanLin (P.toEuclideanLin z) = z := by
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul P
    ((Matrix.isUnit_iff_isUnit_det P).mp (isUnit_of_inv_eq_mul_transpose hM hP)),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma transpose_inv_mul_inv_eq_of_inv_eq_mul_transpose {M P : Matrix ι ι ℝ}
    (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) : (P⁻¹)ᵀ * P⁻¹ = M := by
  have hPinv : P⁻¹ = Pᵀ * M := Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_assoc, ← hP]
    exact Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hMsymm : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian.eq
  rw [hPinv, Matrix.transpose_mul, Matrix.transpose_transpose, hMsymm, Matrix.mul_assoc,
    ← Matrix.mul_assoc P Pᵀ M, ← hP,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.mul_one]

private lemma weightedNorm_toEuclideanLin_of_inv_eq_mul_transpose {M P : Matrix ι ι ℝ}
    (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) (z : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M (P.toEuclideanLin z) = ‖z‖ := by
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin
    (transpose_inv_mul_inv_eq_of_inv_eq_mul_transpose hM hP), inv_toEuclideanLin_cancel hM hP]

private lemma weightedNorm_inv_eq_norm_transpose_of_inv_eq_mul_transpose {M P : Matrix ι ι ℝ}
    (hP : M⁻¹ = P * Pᵀ) (g : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M⁻¹ g = ‖Pᵀ.toEuclideanLin g‖ :=
  Matrix.weightedNorm_eq_norm_toEuclideanLin (by rw [Matrix.transpose_transpose, hP]) g

private lemma posDef_exists_inv_eq_mul_transpose {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ P : Matrix ι ι ℝ, M⁻¹ = P * Pᵀ := by
  refine ⟨(CFC.sqrt M)⁻¹, ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  have htr : ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact congrArg Inv.inv (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  rw [htr]; refine Matrix.inv_eq_left_inv ?_
  calc (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ * M
      = (CFC.sqrt M)⁻¹ * ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * CFC.sqrt M := by
          nth_rw 3 [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet]

private lemma contDiff_toEuclideanLin (P : Matrix ι ι ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n P.toEuclideanLin := by
  have heq : (P.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) P := funext fun x ↦ (Matrix.toEuclideanCLM_apply P x).symm
  rw [heq]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) P).contDiff

private lemma differentiable_toEuclideanLin (P : Matrix ι ι ℝ) :
    Differentiable ℝ P.toEuclideanLin :=
  (contDiff_toEuclideanLin P (n := 1)).differentiable one_ne_zero

private lemma hasGradientAt_comp_toEuclideanLin (P : Matrix ι ι ℝ)
    {F : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι}
    (hd : DifferentiableAt ℝ F (P.toEuclideanLin z)) :
    HasGradientAt (fun y ↦ F (P.toEuclideanLin y))
      (Pᵀ.toEuclideanLin (gradient F (P.toEuclideanLin z))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y ↦ F (Matrix.toEuclideanCLM (𝕜 := ℝ) P y))
      ((toDual ℝ (EuclideanSpace ℝ ι) (gradient F (P.toEuclideanLin z))).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) P)) z :=
    hd.hasGradientAt.hasFDerivAt.comp z (Matrix.toEuclideanCLM (𝕜 := ℝ) P).hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ F (P.toEuclideanLin y))
      ((toDual ℝ (EuclideanSpace ℝ ι) (gradient F (P.toEuclideanLin z))).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) P)) z := by
    simpa only [Matrix.toEuclideanCLM_apply] using h0
  refine h1.congr_fderiv <| ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanCLM_apply]

private lemma gradient_comp_toEuclideanLin (P : Matrix ι ι ℝ) {F : EuclideanSpace ℝ ι → ℝ}
    {z : EuclideanSpace ℝ ι} (hd : DifferentiableAt ℝ F (P.toEuclideanLin z)) :
    gradient (fun y ↦ F (P.toEuclideanLin y)) z =
      Pᵀ.toEuclideanLin (gradient F (P.toEuclideanLin z)) :=
  (hasGradientAt_comp_toEuclideanLin P hd).gradient

private lemma inner_transpose_toEuclideanLin_left (P : Matrix ι ι ℝ) (g v : EuclideanSpace ℝ ι) :
    ⟪Pᵀ.toEuclideanLin g, v⟫_ℝ = ⟪g, P.toEuclideanLin v⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left,
    Matrix.toEuclideanCLM_apply]

private lemma differentiable_comp_toEuclideanLin_iff {M P : Matrix ι ι ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) :
    Differentiable ℝ F ↔ Differentiable ℝ (fun z ↦ F (P.toEuclideanLin z)) := by
  refine ⟨fun hF ↦ hF.comp (differentiable_toEuclideanLin P), fun hf ↦ ?_⟩
  have heq : F = (fun z ↦ F (P.toEuclideanLin z)) ∘ P⁻¹.toEuclideanLin :=
    funext fun w ↦ (congrArg F (toEuclideanLin_inv_cancel hM hP w)).symm
  rw [heq]; exact hf.comp (differentiable_toEuclideanLin P⁻¹)

private lemma isMStronglyConvex_iff_comp_one {M P : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) :
    IsMStronglyConvex M c F ↔
      IsMStronglyConvex (1 : Matrix ι ι ℝ) c (fun z ↦ F (P.toEuclideanLin z)) := by
  rw [isMStronglyConvex_iff, isMStronglyConvex_one_iff,
    ← differentiable_comp_toEuclideanLin_iff hM hP]
  refine and_congr_right fun _ ↦ and_congr_right fun hF ↦ ⟨fun h z z_bar ↦ ?_, fun h w w_bar ↦ ?_⟩
  · have hstep := h (P.toEuclideanLin z) (P.toEuclideanLin z_bar)
    rwa [← map_sub, weightedNorm_toEuclideanLin_of_inv_eq_mul_transpose hM hP,
      ← inner_transpose_toEuclideanLin_left,
      ← gradient_comp_toEuclideanLin P (hF (P.toEuclideanLin z))] at hstep
  · have hw := toEuclideanLin_inv_cancel hM hP w
    have hw_bar := toEuclideanLin_inv_cancel hM hP w_bar
    have hstep := h (P⁻¹.toEuclideanLin w) (P⁻¹.toEuclideanLin w_bar)
    rw [gradient_comp_toEuclideanLin P (hF _), inner_transpose_toEuclideanLin_left, map_sub,
      ← weightedNorm_toEuclideanLin_of_inv_eq_mul_transpose hM hP, map_sub, hw, hw_bar] at hstep
    exact hstep

/-- Pointwise `M`-Polyak–Łojasiewicz inequality implied by `M`-strong convexity. -/
theorem IsMStronglyConvex.two_mul_sub_le_weightedNorm_inv_grad_sq {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F)
    (w w_bar : EuclideanSpace ℝ ι) :
    2 * c * (F w - F w_bar) ≤ Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 := by
  have hlow := hc.le_of_sub w w_bar
  have hinner : -⟪gradient F w, w_bar - w⟫_ℝ = ⟪gradient F w, w - w_bar⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hwn_symm : Matrix.weightedNorm M (w_bar - w) = Matrix.weightedNorm M (w - w_bar) := by
    rw [← neg_sub w w_bar, Matrix.weightedNorm_neg]
  have hcs := Matrix.inner_le_weightedNorm_inv_mul_weightedNorm hM (gradient F w) (w - w_bar)
  set g := Matrix.weightedNorm M⁻¹ (gradient F w)
  set d := Matrix.weightedNorm M (w - w_bar)
  have hsub : F w - F w_bar ≤ g * d - (1 / 2) * c * d ^ 2 := by rw [hwn_symm] at hlow; linarith
  have hc_pos : 0 < c := hc.pos
  have hsq : 0 ≤ (g - c * d) ^ 2 := sq_nonneg _
  nlinarith

/-- Existence and uniqueness of the global minimizer of an `M`-strongly convex function. -/
theorem IsMStronglyConvex.existsUnique_isMinOn_univ {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F) :
    ∃! w_star : EuclideanSpace ℝ ι, IsMinOn F univ w_star := by
  obtain ⟨P, hP⟩ := posDef_exists_inv_eq_mul_transpose hM
  have hf_sc : StrongConvexOn univ c (fun z ↦ F (P.toEuclideanLin z)) :=
    (isMStronglyConvex_one_iff_strongConvexOn.mp
      ((isMStronglyConvex_iff_comp_one hM hP).mp hc)).2.2
  obtain ⟨z_star, hz_min, hz_uniq⟩ :=
    PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hc.pos hf_sc
  refine ⟨P.toEuclideanLin z_star, fun w _ ↦ ?_, fun w hw ↦ ?_⟩
  · have h : F (P.toEuclideanLin z_star) ≤ F (P.toEuclideanLin (P⁻¹.toEuclideanLin w)) :=
      hz_min (mem_univ (P⁻¹.toEuclideanLin w))
    rwa [toEuclideanLin_inv_cancel hM hP] at h
  · have hz : P⁻¹.toEuclideanLin w = z_star := hz_uniq (P⁻¹.toEuclideanLin w) fun z _ ↦ by
      change F (P.toEuclideanLin (P⁻¹.toEuclideanLin w)) ≤ F (P.toEuclideanLin z)
      rw [toEuclideanLin_inv_cancel hM hP]; exact hw (mem_univ (P.toEuclideanLin z))
    rw [← hz, toEuclideanLin_inv_cancel hM hP]

/-- The unique global minimizer of an `M`-strongly convex function `F` under `M.PosDef`. -/
noncomputable def IsMStronglyConvex.minimizer {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F) :
    EuclideanSpace ℝ ι := (hc.existsUnique_isMinOn_univ hM).choose

/-- `hc.minimizer hM` globally minimizes `F` on `Set.univ`. -/
theorem IsMStronglyConvex.isMinOn_minimizer {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F) :
    IsMinOn F univ (hc.minimizer hM) := (hc.existsUnique_isMinOn_univ hM).choose_spec.1

/-- Uniqueness of `hc.minimizer hM` among global minimizers of `F`. -/
theorem IsMStronglyConvex.minimizer_unique {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F)
    {w : EuclideanSpace ℝ ι} (hw : IsMinOn F univ w) : w = hc.minimizer hM :=
  (hc.existsUnique_isMinOn_univ hM).choose_spec.2 w hw

/-- First-order stationarity `gradient F (hc.minimizer hM) = 0` at the global minimizer. -/
@[simp, grind =] theorem IsMStronglyConvex.gradient_minimizer_eq_zero {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F) :
    gradient F (hc.minimizer hM) = 0 := by
  have hloc : IsLocalMin F (hc.minimizer hM) :=
    Filter.Eventually.of_forall fun y ↦ hc.isMinOn_minimizer hM (mem_univ y)
  have hf0 := hloc.hasFDerivAt_eq_zero (hc.differentiable _).hasGradientAt.hasFDerivAt
  exact (toDual ℝ (EuclideanSpace ℝ ι)).injective (hf0.trans (map_zero _).symm)

/-- The global minimum value `F (hc.minimizer hM)` of an `M`-strongly convex function. -/
noncomputable def IsMStronglyConvex.minVal {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F) : ℝ :=
  F (hc.minimizer hM)

/-- Definitional expansion of `IsMStronglyConvex.minVal`. -/
theorem IsMStronglyConvex.minVal_def {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F) :
    hc.minVal hM = F (hc.minimizer hM) := by rfl

/-- Global optimality bound `hc.minVal hM ≤ F w` for every `w`. -/
theorem IsMStronglyConvex.minVal_le {M : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F)
    (w : EuclideanSpace ℝ ι) : hc.minVal hM ≤ F w := hc.isMinOn_minimizer hM (mem_univ w)

/-- Global `M`-Polyak–Łojasiewicz optimality-gap bound at `hc.minVal hM`. -/
theorem IsMStronglyConvex.two_mul_sub_minVal_le_weightedNorm_inv_grad_sq {M : Matrix ι ι ℝ}
    {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F)
    (w : EuclideanSpace ℝ ι) :
    2 * c * (F w - hc.minVal hM) ≤ Matrix.weightedNorm M⁻¹ (gradient F w) ^ 2 := by
  rw [minVal_def]; exact hc.two_mul_sub_le_weightedNorm_inv_grad_sq hM w (hc.minimizer hM)

/-- Euclidean (`M = 1`) global Polyak–Łojasiewicz optimality-gap bound. -/
theorem IsMStronglyConvex.two_mul_sub_minVal_le_norm_grad_sq {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hc : IsMStronglyConvex (1 : Matrix ι ι ℝ) c F)
    (w : EuclideanSpace ℝ ι) :
    2 * c * (F w - hc.minVal Matrix.PosDef.one) ≤ ‖gradient F w‖ ^ 2 := by
  simpa only [inv_one, Matrix.weightedNorm_one] using
    hc.two_mul_sub_minVal_le_weightedNorm_inv_grad_sq Matrix.PosDef.one w

/-- Global `M`-Lipschitz gradient smoothness of `F : EuclideanSpace ℝ ι → ℝ` with `L > 0`. -/
def HasMLipschitzGrad (M : Matrix ι ι ℝ) (L : ℝ) (F : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ F ∧ ∀ w_bar w : EuclideanSpace ℝ ι,
    Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
      L * Matrix.weightedNorm M (w_bar - w)

/-- Definitional expansion of `HasMLipschitzGrad`. -/
theorem hasMLipschitzGrad_def (M : Matrix ι ι ℝ) (L : ℝ) (F : EuclideanSpace ℝ ι → ℝ) :
    HasMLipschitzGrad M L F = (0 < L ∧ Differentiable ℝ F ∧ ∀ w_bar w : EuclideanSpace ℝ ι,
      Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
        L * Matrix.weightedNorm M (w_bar - w)) := by rfl

/-- Characterization of `HasMLipschitzGrad`. -/
@[grind =] theorem hasMLipschitzGrad_iff {M : Matrix ι ι ℝ} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ} :
    HasMLipschitzGrad M L F ↔ 0 < L ∧ Differentiable ℝ F ∧ ∀ w_bar w : EuclideanSpace ℝ ι,
      Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
        L * Matrix.weightedNorm M (w_bar - w) := by rw [hasMLipschitzGrad_def]

/-- Strict positivity of the `M`-Lipschitz gradient constant `L`. -/
theorem HasMLipschitzGrad.pos {M : Matrix ι ι ℝ} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasMLipschitzGrad M L F) : 0 < L := hL.1

/-- Global differentiability of a function with `M`-Lipschitz gradient. -/
theorem HasMLipschitzGrad.differentiable {M : Matrix ι ι ℝ} {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hL : HasMLipschitzGrad M L F) : Differentiable ℝ F := hL.2.1

/-- Dual-norm `M`-Lipschitz bound on gradient differences. -/
theorem HasMLipschitzGrad.weightedNorm_sub_le {M : Matrix ι ι ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hL : HasMLipschitzGrad M L F) (w_bar w : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M⁻¹ (gradient F w_bar - gradient F w) ≤
      L * Matrix.weightedNorm M (w_bar - w) := hL.2.2 w_bar w

/-- Euclidean (`M = 1`) characterization of `HasMLipschitzGrad`. -/
theorem hasMLipschitzGrad_one_iff {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ} :
    HasMLipschitzGrad (1 : Matrix ι ι ℝ) L F ↔ 0 < L ∧ Differentiable ℝ F ∧
      ∀ w_bar w : EuclideanSpace ℝ ι, ‖gradient F w_bar - gradient F w‖ ≤ L * ‖w_bar - w‖ := by
  simp only [hasMLipschitzGrad_iff, inv_one, Matrix.weightedNorm_one]

private lemma hasMLipschitzGrad_iff_comp_one {M P : Matrix ι ι ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) :
    HasMLipschitzGrad M L F ↔
      HasMLipschitzGrad (1 : Matrix ι ι ℝ) L (fun z ↦ F (P.toEuclideanLin z)) := by
  rw [hasMLipschitzGrad_iff, hasMLipschitzGrad_one_iff,
    ← differentiable_comp_toEuclideanLin_iff hM hP]
  refine and_congr_right fun _ ↦ and_congr_right fun hF ↦ ⟨fun h z_bar z ↦ ?_, fun h w_bar w ↦ ?_⟩
  · have hstep := h (P.toEuclideanLin z_bar) (P.toEuclideanLin z)
    rwa [← map_sub, weightedNorm_toEuclideanLin_of_inv_eq_mul_transpose hM hP,
      weightedNorm_inv_eq_norm_transpose_of_inv_eq_mul_transpose hP, map_sub,
      ← gradient_comp_toEuclideanLin P (hF (P.toEuclideanLin z_bar)),
      ← gradient_comp_toEuclideanLin P (hF (P.toEuclideanLin z))] at hstep
  · have hw := toEuclideanLin_inv_cancel hM hP w
    have hw_bar := toEuclideanLin_inv_cancel hM hP w_bar
    have hstep := h (P⁻¹.toEuclideanLin w_bar) (P⁻¹.toEuclideanLin w)
    rw [gradient_comp_toEuclideanLin P (hF _), gradient_comp_toEuclideanLin P (hF _),
      ← map_sub, ← weightedNorm_inv_eq_norm_transpose_of_inv_eq_mul_transpose hP,
      ← weightedNorm_toEuclideanLin_of_inv_eq_mul_transpose hM hP, map_sub, hw, hw_bar] at hstep
    exact hstep

/-- Quadratic upper bound (descent lemma) for a function with `M`-Lipschitz gradient under
`M.PosDef`. -/
theorem HasMLipschitzGrad.apply_le_quadratic_upper {M : Matrix ι ι ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hL : HasMLipschitzGrad M L F)
    (w w_bar : EuclideanSpace ℝ ι) :
    F w ≤ F w_bar + ⟪gradient F w_bar, w - w_bar⟫_ℝ +
      (1 / 2) * L * Matrix.weightedNorm M (w - w_bar) ^ 2 := by
  obtain ⟨P, hP⟩ := posDef_exists_inv_eq_mul_transpose hM
  let f : EuclideanSpace ℝ ι → ℝ := fun z ↦ F (P.toEuclideanLin z)
  obtain ⟨hLpos, hf_diff, hf_lip⟩ :=
    hasMLipschitzGrad_one_iff.mp ((hasMLipschitzGrad_iff_comp_one hM hP).mp hL)
  have htau : TauCeti.HasLipschitzGrad L f (gradient f) := TauCeti.hasLipschitzGrad_iff.mpr
    ⟨hLpos.le, fun z ↦
      PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hf_diff z).hasGradientAt, hf_lip⟩
  have hdesc := htau.apply_le_add_inner_add_div_norm_sq
    (P⁻¹.toEuclideanLin w_bar) (P⁻¹.toEuclideanLin w)
  have hw := toEuclideanLin_inv_cancel hM hP w
  have hw_bar := toEuclideanLin_inv_cancel hM hP w_bar
  have hinner : ⟪gradient f (P⁻¹.toEuclideanLin w_bar),
      P⁻¹.toEuclideanLin w - P⁻¹.toEuclideanLin w_bar⟫_ℝ = ⟪gradient F w_bar, w - w_bar⟫_ℝ := by
    rw [gradient_comp_toEuclideanLin P (hL.differentiable _), hw_bar,
      inner_transpose_toEuclideanLin_left, map_sub, hw, hw_bar]
  have hwn : ‖P⁻¹.toEuclideanLin w - P⁻¹.toEuclideanLin w_bar‖ =
      Matrix.weightedNorm M (w - w_bar) := by
    rw [← weightedNorm_toEuclideanLin_of_inv_eq_mul_transpose hM hP, map_sub, hw, hw_bar]
  have hf_w : f (P⁻¹.toEuclideanLin w) = F w := by dsimp only [f]; rw [hw]
  have hf_wbar : f (P⁻¹.toEuclideanLin w_bar) = F w_bar := by dsimp only [f]; rw [hw_bar]
  rw [hf_w, hf_wbar, hinner, hwn, show L / 2 = (1 / 2) * L by ring] at hdesc; exact hdesc

/-- On a nonempty index type, `M`-strong convexity modulus `c` satisfies `c ≤ L` under
`HasMLipschitzGrad M L F`. -/
theorem IsMStronglyConvex.le_of_hasMLipschitzGrad [Nonempty ι] {M : Matrix ι ι ℝ} {c L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hc : IsMStronglyConvex M c F)
    (hL : HasMLipschitzGrad M L F) : c ≤ L := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i₀) h; simp [v] at h1
  have hv_pos : 0 < Matrix.weightedNorm M (v - 0) ^ 2 := by
    rw [sub_zero]
    exact sq_pos_of_ne_zero fun h0 ↦ hv_ne ((Matrix.weightedNorm_eq_zero_iff_of_posDef hM).mp h0)
  nlinarith [hc.le_of_sub 0 v, hL.apply_le_quadratic_upper hM v 0]

/-! ### 2. Preconditioned Hessian, Spectral Characterizations, and Condition Numbers -/

/-- The preconditioned Hessian matrix `Pᵀ * ∇²F(w) * P` in the standard orthonormal basis. -/
noncomputable def precondHessian (P : Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (w : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Pᵀ * TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) F w * P

/-- Definitional expansion of `precondHessian`. -/
theorem precondHessian_def (P : Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (w : EuclideanSpace ℝ ι) :
    precondHessian P F w =
      Pᵀ * TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) F w * P := by rfl

/-- Reduction of `precondHessian 1 F w` to the standard-basis Hessian matrix. -/
@[simp, grind =] theorem precondHessian_one (F : EuclideanSpace ℝ ι → ℝ)
    (w : EuclideanSpace ℝ ι) :
    precondHessian (1 : Matrix ι ι ℝ) F w =
      TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) F w := by
  rw [precondHessian_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Symmetry (Hermitianness) of the standard-basis Hessian matrix for any `C²` function `F`. -/
theorem isHermitian_hessianMatrix {F : EuclideanSpace ℝ ι → ℝ} (hF : ContDiff ℝ 2 F)
    (w : EuclideanSpace ℝ ι) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) F w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact TauCeti.hessianMatrix_transpose (EuclideanSpace.basisFun ι ℝ) (hF.contDiffAt (x := w))

/-- Symmetry (Hermitianness) of `precondHessian P F w` for any `P` and `C²` function `F`. -/
theorem isHermitian_precondHessian (P : Matrix ι ι ℝ) {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) (w : EuclideanSpace ℝ ι) : (precondHessian P F w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, precondHessian_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    TauCeti.hessianMatrix_transpose (EuclideanSpace.basisFun ι ℝ) (hF.contDiffAt (x := w)),
    Matrix.mul_assoc]

private lemma toEuclideanLin_hessianMatrix (f : EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f w).toEuclideanLin =
      (TauCeti.hessianOperator f w).toLinearMap := by
  rw [TauCeti.hessianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_toMatrix]

private lemma toEuclideanCLM_hessianMatrix (f : EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f w) =
      TauCeti.hessianOperator f w :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [Matrix.toEuclideanCLM_apply]
    exact LinearMap.congr_fun (toEuclideanLin_hessianMatrix f w) v

private lemma hessianMatrix_comp_toEuclideanLin (P : Matrix ι ι ℝ)
    {F : EuclideanSpace ℝ ι → ℝ} (hF : ContDiff ℝ 2 F) (z : EuclideanSpace ℝ ι) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) (fun y ↦ F (P.toEuclideanLin y)) z =
      precondHessian P F (P.toEuclideanLin z) := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hgrad_eq : gradient (fun y ↦ F (P.toEuclideanLin y)) =
      fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Pᵀ
        (gradient F (Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) := funext fun y ↦ by
    simp only [Matrix.toEuclideanCLM_apply]; exact gradient_comp_toEuclideanLin P (hd _)
  have hfd_F : HasFDerivAt (gradient F) (TauCeti.hessianOperator F (P.toEuclideanLin z))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P z) := by
    rw [Matrix.toEuclideanCLM_apply]
    exact (hF.contDiffAt (x := P.toEuclideanLin z)).hasStrictFDerivAt_gradient.hasFDerivAt
  have hop : TauCeti.hessianOperator (fun y ↦ F (P.toEuclideanLin y)) z =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Pᵀ).comp
        ((TauCeti.hessianOperator F (P.toEuclideanLin z)).comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ) P)) := by
    rw [← TauCeti.fderiv_gradient, hgrad_eq]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) Pᵀ).hasFDerivAt.comp z
      (hfd_F.comp z (Matrix.toEuclideanCLM (𝕜 := ℝ) P).hasFDerivAt)).fderiv
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun v ↦ ?_
  rw [toEuclideanLin_hessianMatrix, ContinuousLinearMap.coe_coe, hop,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply, precondHessian_def, Matrix.mul_toEuclideanLin_apply,
    Matrix.mul_toEuclideanLin_apply, toEuclideanLin_hessianMatrix, ContinuousLinearMap.coe_coe]

private lemma eigenvalues_congr_eq {A B : Matrix ι ι ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : ι) : hA.eigenvalues i = hB.eigenvalues i := by
  subst hAB; rfl

private lemma inner_eigenvectorBasis_self_eq_eigenvalue {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (i : ι) :
    ⟪hA.eigenvectorBasis i, A.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℝ = hA.eigenvalues i := by
  have heig : A.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i) • hA.eigenvectorBasis i := WithLp.ofLp_injective 2 <| by
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis i
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.norm_eq_one i,
    one_pow, mul_one]

/-- Euclidean (`M = 1`) second-order spectral characterization of strong convexity. -/
theorem isMStronglyConvex_one_iff_eigenvalues_ge {c : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) (hc : 0 < c) :
    IsMStronglyConvex (1 : Matrix ι ι ℝ) c F ↔
      ∀ w i, c ≤ (isHermitian_hessianMatrix hF w).eigenvalues i := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  rw [isMStronglyConvex_one_iff_strongConvexOn]
  refine ⟨fun ⟨_, _, hsc⟩ w i ↦ ?_, fun heig ↦ ⟨hc, hd, ?_⟩⟩
  · have hmono :=
      (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
        convex_univ fun x _ ↦ (hd x).hasGradientAt).mp hsc
    set v := (isHermitian_hessianMatrix hF w).eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := (isHermitian_hessianMatrix hF w).eigenvectorBasis.norm_eq_one i
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hφ : HasDerivAt (fun t : ℝ ↦ ⟪v, gradient F (w + t • v)⟫_ℝ)
        ⟪v, TauCeti.hessianOperator F w v⟫_ℝ 0 := by
      have hfd : HasFDerivAt (gradient F) (TauCeti.hessianOperator F w) (w + (0 : ℝ) • v) := by
        simpa using (hF.contDiffAt (x := w)).hasStrictFDerivAt_gradient.hasFDerivAt
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 hline)
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        c ≤ t⁻¹ • (⟪v, gradient F (w + (0 + t) • v)⟫_ℝ -
          ⟪v, gradient F (w + (0 : ℝ) • v)⟫_ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hm := hmono w (mem_univ w) (w + t • v) (mem_univ _)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hv_norm, mul_one,
        inner_smul_right, inner_sub_left] at hm
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      rw [real_inner_comm (gradient F (w + t • v)) v, real_inner_comm (gradient F w) v,
        le_inv_mul_iff₀ ht]
      nlinarith
    have hge : c ≤ ⟪v, TauCeti.hessianOperator F w v⟫_ℝ :=
      ge_of_tendsto hφ.tendsto_slope_zero_right hslope
    rwa [← ContinuousLinearMap.coe_coe, ← toEuclideanLin_hessianMatrix,
      inner_eigenvectorBasis_self_eq_eigenvalue] at hge
  · rw [strongConvexOn_iff_convex]
    let q : EuclideanSpace ℝ ι → ℝ := fun z ↦ c / 2 * ‖z‖ ^ 2
    have hq_diff : Differentiable ℝ q :=
      ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ ι) (n := (2 : WithTop ℕ∞))).differentiable
        (by norm_num)).const_mul (c / 2)
    have hg_diff : Differentiable ℝ (fun z ↦ F z - q z) := hd.sub hq_diff
    have hg_grad :
        gradient (fun z ↦ F z - q z) = fun z ↦ gradient F z - c • z := funext fun z ↦ by
      have hqz : gradient q z = c • z := by
        simpa only [q, add_zero] using TauCeti.gradient_mul_norm_sq_add c 0 z
      change gradient (F - q) z = gradient F z - c • z
      rw [TauCeti.gradient_sub (hd z) (hq_diff z), hqz]
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (H := fun z ↦ TauCeti.hessianOperator F z - c • ContinuousLinearMap.id ℝ _)
      (fun z _ ↦ hg_diff z) (fun z _ ↦ ?_) (fun z _ d ↦ ?_)
    · rw [hg_grad]
      exact (hF.contDiffAt (x := z)).hasStrictFDerivAt_gradient.hasFDerivAt.sub
        ((hasFDerivAt_id z).const_smul c)
    · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      by_cases hι : Nonempty ι
      · have hmin : c ≤ (isHermitian_hessianMatrix hF z).minEigenvalue := by
          obtain ⟨i, hi⟩ :=
            (isHermitian_hessianMatrix hF z).isLeast_range_eigenvalues_minEigenvalue.1
          exact hi ▸ heig z i
        have hlow := (isHermitian_hessianMatrix hF z).minEigenvalue_mul_norm_sq_le_re_inner d
        rw [RCLike.re_to_real, toEuclideanLin_hessianMatrix, ContinuousLinearMap.coe_coe,
          real_inner_comm] at hlow
        linarith [mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖d‖)]
      · rw [not_nonempty_iff] at hι; rw [Subsingleton.elim d 0]; simp

private lemma eigenvalues_precondHessian_eq_comp {M P : Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) (hF : ContDiff ℝ 2 F)
    (hf2 : ContDiff ℝ 2 (fun z ↦ F (P.toEuclideanLin z))) (w : EuclideanSpace ℝ ι) (i : ι) :
    (isHermitian_precondHessian P hF w).eigenvalues i =
      (isHermitian_hessianMatrix hf2 (P⁻¹.toEuclideanLin w)).eigenvalues i :=
  eigenvalues_congr_eq (by
    rw [hessianMatrix_comp_toEuclideanLin P hF, toEuclideanLin_inv_cancel hM hP])
    (isHermitian_precondHessian P hF w) (isHermitian_hessianMatrix hf2 _) i

private lemma eigenvalues_comp_eq_precondHessian (P : Matrix ι ι ℝ) {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) (hf2 : ContDiff ℝ 2 (fun z ↦ F (P.toEuclideanLin z)))
    (z : EuclideanSpace ℝ ι) (i : ι) :
    (isHermitian_hessianMatrix hf2 z).eigenvalues i =
      (isHermitian_precondHessian P hF (P.toEuclideanLin z)).eigenvalues i :=
  eigenvalues_congr_eq (hessianMatrix_comp_toEuclideanLin P hF z)
    (isHermitian_hessianMatrix hf2 z) (isHermitian_precondHessian P hF _) i

/-- Spectral characterization of `M`-strong convexity under `M.PosDef`, `M⁻¹ = P * Pᵀ`, and
`ContDiff ℝ 2 F`: `IsMStronglyConvex M c F` (`c > 0`) holds iff all eigenvalues of
`precondHessian P F w` are at least `c` everywhere. -/
theorem isMStronglyConvex_iff_eigenvalues_ge {M P : Matrix ι ι ℝ} {c : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) (hF : ContDiff ℝ 2 F)
    (hc : 0 < c) :
    IsMStronglyConvex M c F ↔ ∀ w i, c ≤ (isHermitian_precondHessian P hF w).eigenvalues i := by
  have hf2 : ContDiff ℝ 2 (fun z ↦ F (P.toEuclideanLin z)) := hF.comp (contDiff_toEuclideanLin P)
  rw [isMStronglyConvex_iff_comp_one hM hP, isMStronglyConvex_one_iff_eigenvalues_ge hf2 hc]
  exact ⟨fun h w i ↦ (eigenvalues_precondHessian_eq_comp hM hP hF hf2 w i).symm ▸ h _ i,
    fun h z i ↦ (eigenvalues_comp_eq_precondHessian P hF hf2 z i).symm ▸ h _ i⟩

/-- Euclidean (`M = 1`) two-sided spectral characterization of `L`-Lipschitz gradients. -/
theorem hasMLipschitzGrad_one_iff_abs_eigenvalues_le {L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) (hL : 0 < L) :
    HasMLipschitzGrad (1 : Matrix ι ι ℝ) L F ↔
      ∀ w i, |(isHermitian_hessianMatrix hF w).eigenvalues i| ≤ L := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hgrad_diff : Differentiable ℝ (gradient F) :=
    (hF.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  rw [hasMLipschitzGrad_one_iff]
  refine ⟨fun ⟨_, _, hlip⟩ w i ↦ ?_, fun heig ↦ ⟨hL, hd, fun w_bar w ↦ ?_⟩⟩
  · have hop_le : ‖TauCeti.hessianOperator F w‖ ≤ L := by
      refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun v ↦ ?_
      have hline : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
      have hderiv : HasDerivAt (fun t : ℝ ↦ gradient F (w + t • v))
          (TauCeti.hessianOperator F w v) 0 := by
        have hfd : HasFDerivAt (gradient F) (TauCeti.hessianOperator F w) (w + (0 : ℝ) • v) := by
          simpa using (hF.contDiffAt (x := w)).hasStrictFDerivAt_gradient.hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hline
      have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ‖t⁻¹ • (gradient F (w + (0 + t) • v) - gradient F (w + (0 : ℝ) • v))‖ ≤ L * ‖v‖ := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [zero_add, zero_smul, add_zero, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        rw [inv_mul_le_iff₀ ht]; have hl := hlip (w + t • v) w
        rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, ← mul_assoc,
          mul_comm L t, mul_assoc] at hl
      exact le_of_tendsto hderiv.tendsto_slope_zero_right.norm hslope
    have hnorm_mat : ‖TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) F w‖ ≤ L := by
      rwa [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_hessianMatrix]
    rw [(isHermitian_hessianMatrix hF w).l2_opNorm_eq_norm_eigenvalues] at hnorm_mat
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (isHermitian_hessianMatrix hF w).eigenvalues i).trans hnorm_mat
  · refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hgrad_diff z) (fun z _ ↦ ?_) (mem_univ w) (mem_univ w_bar)
    rw [TauCeti.fderiv_gradient, ← toEuclideanCLM_hessianMatrix, Matrix.l2_opNorm_toEuclideanCLM,
      (isHermitian_hessianMatrix hF z).l2_opNorm_eq_norm_eigenvalues]
    exact (pi_norm_le_iff_of_nonneg hL.le).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using heig z i

/-- Two-sided spectral characterization of `M`-Lipschitz gradients under `M.PosDef`,
`M⁻¹ = P * Pᵀ`, and `ContDiff ℝ 2 F`. -/
theorem hasMLipschitzGrad_iff_abs_eigenvalues_le {M P : Matrix ι ι ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) (hF : ContDiff ℝ 2 F)
    (hL : 0 < L) :
    HasMLipschitzGrad M L F ↔ ∀ w i, |(isHermitian_precondHessian P hF w).eigenvalues i| ≤ L := by
  have hf2 : ContDiff ℝ 2 (fun z ↦ F (P.toEuclideanLin z)) := hF.comp (contDiff_toEuclideanLin P)
  rw [hasMLipschitzGrad_iff_comp_one hM hP, hasMLipschitzGrad_one_iff_abs_eigenvalues_le hf2 hL]
  exact ⟨fun h w i ↦ (eigenvalues_precondHessian_eq_comp hM hP hF hf2 w i).symm ▸ h _ i,
    fun h z i ↦ (eigenvalues_comp_eq_precondHessian P hF hf2 z i).symm ▸ h _ i⟩

private lemma eigenvalues_hessianMatrix_nonneg_of_convexOn {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ univ f) (z : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ (isHermitian_hessianMatrix hf z).eigenvalues i := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient (x := z) Filter.univ_mem
    (Filter.Eventually.of_forall hd)
    (hf.contDiffAt (x := z)).hasStrictFDerivAt_gradient.hasFDerivAt
  have hv := hpos.2 ((isHermitian_hessianMatrix hf z).eigenvectorBasis i)
  rwa [ContinuousLinearMap.coe_coe, real_inner_comm, ← ContinuousLinearMap.coe_coe,
    ← toEuclideanLin_hessianMatrix, inner_eigenvectorBasis_self_eq_eigenvalue] at hv

/-- One-sided spectral characterization of `M`-Lipschitz gradients for convex `C²` functions. -/
theorem hasMLipschitzGrad_iff_eigenvalues_le_of_convexOn {M P : Matrix ι ι ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) (hF : ContDiff ℝ 2 F)
    (hconv : ConvexOn ℝ univ F) (hL : 0 < L) :
    HasMLipschitzGrad M L F ↔ ∀ w i, (isHermitian_precondHessian P hF w).eigenvalues i ≤ L := by
  have hf2 : ContDiff ℝ 2 (fun z ↦ F (P.toEuclideanLin z)) := hF.comp (contDiff_toEuclideanLin P)
  have hf_conv : ConvexOn ℝ univ (fun z ↦ F (P.toEuclideanLin z)) :=
    hconv.comp_linearMap P.toEuclideanLin
  rw [hasMLipschitzGrad_iff_abs_eigenvalues_le hM hP hF hL]
  refine forall_congr' fun w ↦ forall_congr' fun i ↦ ?_
  rw [abs_of_nonneg ((eigenvalues_precondHessian_eq_comp hM hP hF hf2 w i).symm ▸
    eigenvalues_hessianMatrix_nonneg_of_convexOn hf2 hf_conv (P⁻¹.toEuclideanLin w) i)]

/-- Euclidean (`M = 1`) one-sided spectral characterization of `L`-Lipschitz gradients for convex
`C²` functions. -/
theorem hasMLipschitzGrad_one_iff_eigenvalues_le_of_convexOn {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hF : ContDiff ℝ 2 F) (hconv : ConvexOn ℝ univ F)
    (hL : 0 < L) :
    HasMLipschitzGrad (1 : Matrix ι ι ℝ) L F ↔
      ∀ w i, (isHermitian_hessianMatrix hF w).eigenvalues i ≤ L := by
  have h1 : (1 : Matrix ι ι ℝ)⁻¹ = (1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ)ᵀ := by simp
  rw [hasMLipschitzGrad_iff_eigenvalues_le_of_convexOn Matrix.PosDef.one h1 hF hconv hL]
  refine forall_congr' fun w ↦ forall_congr' fun i ↦ ?_
  rw [eigenvalues_congr_eq (precondHessian_one F w)
    (isHermitian_precondHessian 1 hF w) (isHermitian_hessianMatrix hF w) i]

/-- Under `IsMStronglyConvex M c F` and `HasMLipschitzGrad M L F` on a nonempty index type,
`(precondHessian P F w).l2CondNumber ≤ L / c`. -/
theorem l2CondNumber_precondHessian_le [Nonempty ι] {M P : Matrix ι ι ℝ} {c L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hP : M⁻¹ = P * Pᵀ) (hF : ContDiff ℝ 2 F)
    (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F) (w : EuclideanSpace ℝ ι) :
    (precondHessian P F w).l2CondNumber ≤ L / c := by
  have heig_ge := (isMStronglyConvex_iff_eigenvalues_ge hM hP hF hc.pos).mp hc w
  have heig_le := (hasMLipschitzGrad_iff_abs_eigenvalues_le hM hP hF hL.pos).mp hL w
  have hH_herm := isHermitian_precondHessian P hF w
  have hH_pd : (precondHessian P F w).PosDef :=
    hH_herm.posDef_iff_eigenvalues_pos.mpr fun i ↦ hc.pos.trans_le (heig_ge i)
  have hmin : c ≤ hH_pd.isHermitian.minEigenvalue := by
    obtain ⟨i, hi⟩ := hH_pd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hi, eigenvalues_congr_eq rfl hH_pd.isHermitian hH_herm i]; exact heig_ge i
  have hmax : hH_pd.isHermitian.maxEigenvalue ≤ L := by
    obtain ⟨i, hi⟩ := hH_pd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi, eigenvalues_congr_eq rfl hH_pd.isHermitian hH_herm i]
    exact (le_abs_self _).trans (heig_le i)
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hH_pd]
  exact div_le_div₀ hL.pos.le hmax hc.pos hmin

/-- Euclidean (`M = 1`) condition-number upper bound
`(TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) F w).l2CondNumber ≤ L / c`. -/
theorem l2CondNumber_hessianMatrix_le [Nonempty ι] {c L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) (hc : IsMStronglyConvex (1 : Matrix ι ι ℝ) c F)
    (hL : HasMLipschitzGrad (1 : Matrix ι ι ℝ) L F) (w : EuclideanSpace ℝ ι) :
    (TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) F w).l2CondNumber ≤ L / c := by
  have h1 : (1 : Matrix ι ι ℝ)⁻¹ = (1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ)ᵀ := by simp
  simpa only [precondHessian_one] using
    l2CondNumber_precondHessian_le Matrix.PosDef.one h1 hF hc hL w

/-- One-dimensional nonconvex counterexample showing that the one-sided upper eigenvalue condition
`λ_i(Pᵀ ∇²F(w) P) ≤ L` does not imply `HasMLipschitzGrad` without convexity or a lower eigenvalue
bound: for `F(w) = -‖w‖²` on `EuclideanSpace ℝ (Fin 1)`, `F` is `C²`, every eigenvalue of its
Hessian is `-2 ≤ 1`, yet `F` does not have `1`-Lipschitz gradient. -/
theorem not_hasMLipschitzGrad_neg_quad_counterexample :
    ∃ hF : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 1) ↦ -‖w‖ ^ 2),
      (∀ w i,
        (isHermitian_precondHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) hF w).eigenvalues i ≤ 1) ∧
        ¬ HasMLipschitzGrad (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
            (fun w : EuclideanSpace ℝ (Fin 1) ↦ -‖w‖ ^ 2) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ -‖w‖ ^ 2
  have hF_eq : F = fun w ↦ (-2 : ℝ) / 2 * ‖w‖ ^ 2 + 0 := by ext w; dsimp only [F]; ring
  have hF : ContDiff ℝ 2 F := (contDiff_norm_sq ℝ).neg
  have hgrad_apply : ∀ w, gradient F w = (-2 : ℝ) • w := fun w ↦ by
    rw [hF_eq, TauCeti.gradient_mul_norm_sq_add]
  refine ⟨hF, fun w i ↦ ?_, fun hlip ↦ ?_⟩
  · have hop : TauCeti.hessianOperator F w = (-2 : ℝ) • ContinuousLinearMap.id ℝ _ := by
      rw [← TauCeti.fderiv_gradient, funext hgrad_apply]
      exact ((hasFDerivAt_id w).const_smul (-2 : ℝ)).fderiv
    set hH := isHermitian_hessianMatrix hF w
    have hv := inner_eigenvectorBasis_self_eq_eigenvalue hH i
    rw [toEuclideanLin_hessianMatrix, ContinuousLinearMap.coe_coe, hop, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.norm_eq_one i, one_pow, mul_one] at hv
    rw [eigenvalues_congr_eq (precondHessian_one F w)
      (isHermitian_precondHessian 1 hF w) hH i]
    linarith
  · obtain ⟨_, _, hsub⟩ := hasMLipschitzGrad_one_iff.mp hlip
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hbad := hsub e₀ 0
    rw [hgrad_apply e₀, hgrad_apply 0, smul_zero, sub_zero, sub_zero, norm_smul, he₀] at hbad
    norm_num at hbad

end GlobalCurvature

/-! ### 3. Joint Non-Vacuity Witness -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `M = diag(1, 4)` and
`P = diag(1, 1 / 2)`: `M.PosDef`, `M⁻¹ = P * Pᵀ`, and `F(w) = (1 / 2) ‖w‖_M²` satisfies both
`IsMStronglyConvex M 1 F` and `HasMLipschitzGrad M 1 F`. -/
theorem anisotropic_quadratic_global_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2
    Nontrivial (Fin 2) ∧ M.PosDef ∧ M⁻¹ = P * Pᵀ ∧
      IsMStronglyConvex M 1 F ∧ HasMLipschitzGrad M 1 F := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP : M⁻¹ = P * Pᵀ := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, P]; norm_num
  have hf_eq : (fun z ↦ F (P.toEuclideanLin z)) = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + 0 := by
    ext z; simp [F, weightedNorm_toEuclideanLin_of_inv_eq_mul_transpose hM hP]
  have hf_diff :
      Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ F (P.toEuclideanLin z)) := by
    rw [hf_eq]
    exact (((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2))
      (n := (2 : WithTop ℕ∞))).differentiable (by norm_num)).const_mul (1 / 2)).add_const 0
  have hf_grad : ∀ z, gradient (fun y ↦ F (P.toEuclideanLin y)) z = z := fun z ↦ by
    rw [hf_eq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have hf_sc1 : IsMStronglyConvex (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (fun z ↦ F (P.toEuclideanLin z)) := isMStronglyConvex_one_iff.mpr ⟨zero_lt_one, hf_diff,
    fun z z_bar ↦ by
      rw [hf_grad z, congrFun hf_eq z, congrFun hf_eq z_bar, inner_sub_right,
        real_inner_self_eq_norm_sq]
      linarith [norm_sub_sq_real z_bar z, real_inner_comm z z_bar]⟩
  have hf_lip1 : HasMLipschitzGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (fun z ↦ F (P.toEuclideanLin z)) := hasMLipschitzGrad_one_iff.mpr ⟨zero_lt_one, hf_diff,
    fun z_bar z ↦ by rw [hf_grad, hf_grad, one_mul]⟩
  exact ⟨inferInstance, hM, hP, (isMStronglyConvex_iff_comp_one hM hP).mpr hf_sc1,
    (hasMLipschitzGrad_iff_comp_one hM hP).mpr hf_lip1⟩

end Papers.arxiv_2511_19716
