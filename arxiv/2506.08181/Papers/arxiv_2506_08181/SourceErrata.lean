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

public import Papers.arxiv_2506_08181.LocalRates
public import Papers.arxiv_2506_08181.Algorithm2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Source Discrepancies in `arXiv:2506.08181v1`

This module provides compiling counterexamples on `EuclideanSpace ℝ (Fin n)` satisfying all
standing and local assumptions of `arXiv:2506.08181v1` for the three mathematical discrepancies
documented in `README.md#formalization-notes`, proved under standard Lean axioms:

## Source correspondence

- **Assumption **(A3)** (`manuscript_mcrm.tex` lines 737–741, telescoped at lines 744–755 for
  `\label{ineq:nabla2F defpositiva}` in Theorem 3.6 `\label{thm:3.3}`)**:
  `erratum_paperA3_not_implies_hessianOp_ge_of_t0_gt_one` constructs a smooth strongly coercive
  objective on `EuclideanSpace ℝ (Fin 1)` satisfying **(A1)** (`HasLipschitzHessian`), **(A2)**
  (`HasLowerBound`), `x₀ ≠ x₁`, literal **(A3)** (`HasPaperA3`) at `t₀ = 2` with `μ = 1`, and
  **(A4)** (`HasLocalInexactCondition`), together with a valid `MCRMTrace` where
  `∇² F_1(x_3) nsucceq I` because the cubic margin at `t₀ = 2` is `(σ_2 / 12) ‖x_2 - x_1‖^3`
  rather than `(σ_1 / 12) ‖x_1 - x_0‖^3`. The sharp repair `HasLevelSetStrongHessian` (coinciding
  with `HasPaperA3` at `t₀ = 1`) is proved in `LocalContraction.lean`.
- **Lemma 3.14 (`\label{lem:2.356457}`, Eqs. `\label{eq:2.148990}` and `\label{eq:2.17mais34}`,
  `manuscript_mcrm.tex` lines 1189–1202 and Appendix D Eq. `\label{eq:890109}`, lines 1602–1612)**:
  `erratum_fwdFourPtFD_exceeds_two_thirds_bound` shows on `F(x) = (1 / 6) x_0^2 |x_0|` (`n = 1`,
  `m = 1`, `L_1 = 1`, `F_* = 0`) that at `x = 0, h = 1` the symmetrized forward four-point stencil
  `fwdFourPtFDMatrix` has operator-norm error `1 > 2 / 3 = (2 * n * L_1 / 3) * h`, matching the
  sharp `n * L_j * h` bound proved in `norm_hessResidual_fwdFourPtFD_le`.
- **Subsection 3.3.2 (Lemma 3.12 `\label{lem:2.3}`, Eq. `\label{eq:2.142}`, `manuscript_mcrm.tex`
  lines 1152–1155 vs. Appendix C lines 1564–1570)**:
  `literalPaperCentralGradFDMatrix` and `erratum_literal_centralGradFD_col_typo` show on
  `F(x) = (1 / 2) ‖x‖^2` over `EuclideanSpace ℝ (Fin 2)` (`L_1 = 0`, `F_* = 0`) that the printed
  final column `(∇ F_j(x + h e_n) - ∇ F_j(x - h e_1)) / (2 h)` (with `e_1` instead of `e_n`) yields
  nonzero Hessian error `≥ 1 / 4 > 0 = (√2 * L_1 / 2) * h`, whereas `centralGradFDMatrix` achieves
  the exact `(√n * L_j / 2) * h` bound in `norm_hessResidual_centralGradFD_le`.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Topology ContinuousLinearMap Set
open scoped ContDiff RealInnerProductSpace InnerProductSpace Gradient BigOperators Matrix

/-! ### 1. One-Dimensional Euclidean Lifting Helpers -/

private noncomputable abbrev proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private noncomputable abbrev e1_0 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private theorem fin1_eq_proj0_smul (u : EuclideanSpace ℝ (Fin 1)) :
    u = proj0 u • e1_0 := by
  ext i
  fin_cases i
  simp [proj0, e1_0]

private theorem fin1_norm_eq_abs_proj0 (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ = |proj0 u| := by
  conv_lhs => rw [fin1_eq_proj0_smul u]
  rw [norm_smul, Real.norm_eq_abs]
  simp [e1_0]

private theorem lift1D_gradient {φ φ' : ℝ → ℝ}
    (hd1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (proj0 y)) x = φ' (proj0 x) • e1_0 := by
  have hfderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (proj0 y))
      (φ' (proj0 x) • proj0) x := by
    have h := (hd1 (proj0 x)).hasFDerivAt.comp x proj0.hasFDerivAt
    have heq_f : φ ∘ proj0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (proj0 y) := rfl
    have heq_L : (ContinuousLinearMap.toSpanSingleton ℝ (φ' (proj0 x))).comp proj0 =
        φ' (proj0 x) • proj0 := by
      ext v
      simp [mul_comm]
    rwa [heq_f, heq_L] at h
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (proj0 y))
      (φ' (proj0 x) • e1_0) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq_dual :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (φ' (proj0 x) • e1_0) =
          φ' (proj0 x) • proj0 := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, e1_0, proj0, EuclideanSpace.inner_single_left]
    rwa [heq_dual]
  exact hgrad.gradient

private theorem lift1D_hessianOp {φ φ' φ'' : ℝ → ℝ}
    (hd1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s)
    (hd2 : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s) (x : EuclideanSpace ℝ (Fin 1)) :
    hessianOp (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (proj0 y)) x =
      φ'' (proj0 x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hgrad_eq : gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (proj0 y)) =
      fun y ↦ φ' (proj0 y) • e1_0 := funext (lift1D_gradient hd1)
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ' (proj0 y))
      (φ'' (proj0 x) • proj0) x := by
    have h := (hd2 (proj0 x)).hasFDerivAt.comp x proj0.hasFDerivAt
    have heq_f : φ' ∘ proj0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ φ' (proj0 y) := rfl
    have heq_L : (ContinuousLinearMap.toSpanSingleton ℝ (φ'' (proj0 x))).comp proj0 =
        φ'' (proj0 x) • proj0 := by
      ext v
      simp [mul_comm]
    rwa [heq_f, heq_L] at h
  have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ' (proj0 y) • e1_0)
      (φ'' (proj0 x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    convert hf1.smul_const e1_0 using 1
    ext v i
    fin_cases i
    simp [proj0, e1_0, mul_comm]
  rw [hessianOp_def, hgrad_eq, hf2.fderiv]

private theorem lift1D_hasLipschitzHessian {φ φ' φ'' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hcd : ContDiff ℝ 2 φ) (hd1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s)
    (hd2 : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s)
    (hlip : ∀ s t : ℝ, |φ'' s - φ'' t| ≤ K * |s - t|) :
    HasLipschitzHessian (fun (x : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ φ (proj0 x))
      (fun _ ↦ K) := by
  rw [hasLipschitzHessian_iff]
  intro j
  refine ⟨hcd.comp proj0.contDiff, hK, fun y z ↦ ?_⟩
  rw [lift1D_hessianOp hd1 hd2 y, lift1D_hessianOp hd1 hd2 z, ← sub_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _)) fun v ↦ ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
  have h1 := hlip (proj0 y) (proj0 z)
  have h2 : |proj0 y - proj0 z| = ‖y - z‖ := by
    rw [← map_sub, fin1_norm_eq_abs_proj0]
  rw [h2] at h1
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-! ### 2. Counterexample to `HasPaperA3` Along Iterates for `t₀ > 1` -/

private noncomputable def phi1 (s : ℝ) : ℝ :=
  (1 / 20 : ℝ) * s ^ 2 + s ^ 2 / (1 + s ^ 2)

private noncomputable def phi1' (s : ℝ) : ℝ :=
  (1 / 10 : ℝ) * s + 2 * s / (1 + s ^ 2) ^ 2

private noncomputable def phi1'' (s : ℝ) : ℝ :=
  1 / 10 + (2 - 6 * s ^ 2) / (1 + s ^ 2) ^ 3

private noncomputable def phi1''' (s : ℝ) : ℝ :=
  (24 * s ^ 3 - 24 * s) / (1 + s ^ 2) ^ 4

private theorem hasDerivAt_phi1 (s : ℝ) : HasDerivAt phi1 (phi1' s) s := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 20 : ℝ) * t ^ 2) ((1 / 10 : ℝ) * s) s := by
    convert hsq.const_mul (1 / 20 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2)) (2 * s / (1 + s ^ 2) ^ 2) s := by
    convert HasDerivAt.div hsq (hsq.const_add 1) hden using 1
    ring
  exact h1.add h2

private theorem hasDerivAt_phi1' (s : ℝ) : HasDerivAt phi1' (phi1'' s) s := by
  have hden : (1 + s ^ 2) ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 10 : ℝ) * t) (1 / 10 : ℝ) s := by
    simpa using (hasDerivAt_id' s).const_mul (1 / 10 : ℝ)
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id' s).const_mul 2
  have hden_d : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) (2 * (1 + s ^ 2) * (2 * s)) s := by
    convert (hsq.const_add 1).pow 2 using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 + t ^ 2) ^ 2)
      ((2 - 6 * s ^ 2) / (1 + s ^ 2) ^ 3) s := by
    convert HasDerivAt.div hnum hden_d hden using 1
    have hp : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp [hp]
    ring
  exact h1.add h2

private theorem hasDerivAt_phi1'' (s : ℝ) : HasDerivAt phi1'' (phi1''' s) s := by
  have hden : (1 + s ^ 2) ^ 3 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 - 6 * t ^ 2) (-12 * s) s := by
    convert (hasDerivAt_const s (2 : ℝ)).sub (hsq.const_mul 6) using 1
    ring
  have hden_d : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 3) (3 * (1 + s ^ 2) ^ 2 * (2 * s)) s := by
    convert (hsq.const_add 1).pow 3 using 1
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3) (phi1''' s) s := by
    convert HasDerivAt.div hnum hden_d hden using 1
    dsimp only [phi1''']
    have hp : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp [hp]
    ring
  exact h2.const_add (1 / 10 : ℝ)

private theorem lipschitz_phi1'' (s t : ℝ) : |phi1'' s - phi1'' t| ≤ 24 * |s - t| := by
  have hbound : ∀ u ∈ (Set.univ : Set ℝ), ‖phi1''' u‖ ≤ 24 := by
    intro u _
    rw [Real.norm_eq_abs, phi1''', abs_div, abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 4),
      div_le_iff₀ (by positivity)]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (u ^ 4), sq_nonneg (u ^ 3), sq_nonneg (u ^ 2),
        sq_nonneg (u ^ 2 + u / 2), sq_nonneg (u - 1 / 2)]
    · nlinarith [sq_nonneg (u ^ 4), sq_nonneg (u ^ 3), sq_nonneg (u ^ 2),
        sq_nonneg (u ^ 2 - u / 2), sq_nonneg (u + 1 / 2)]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := phi1'') (f' := phi1''') (s := Set.univ) (C := 24)
    (fun u _ ↦ (hasDerivAt_phi1'' u).hasDerivWithinAt) hbound convex_univ (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs] using hmvt

private noncomputable abbrev erratum1Obj (x : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : ℝ :=
  phi1 (proj0 x)

private theorem contDiff_phi1 : ContDiff ℝ 2 phi1 := by
  unfold phi1
  refine (contDiff_const.mul (contDiff_id.pow 2)).add ?_
  exact (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun s ↦ by positivity

private noncomputable def erratum1Seq : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => (201 / 10 : ℝ) • e1_0
  | 1 => (20 : ℝ) • e1_0
  | 2 => (1 / 10 : ℝ) • e1_0
  | 3 => (2 : ℝ) • e1_0
  | _ + 4 => 0

private noncomputable def erratum1Config : MCRMConfig 1 1 where
  x₀ := erratum1Seq 0
  x₁ := erratum1Seq 1
  σ₁ := 1 / 100
  θ := 100
  α := 2
  κGBar := 0
  κHBar := 1000
  hσ₁ := by norm_num
  hθ := by norm_num
  hα := one_lt_two
  hκG := le_rfl
  hκH := by norm_num

private noncomputable def erratum1HTrialScalar : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => -10
  | 3 => 0
  | _ + 4 => 21 / 10

private noncomputable def erratum1HTrial (t : ℕ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  erratum1HTrialScalar t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

private theorem opNorm_smul_id_fin1 (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ |c| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v ↦ ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]

private theorem isSelfAdjoint_smul_id_fin1 (c : ℝ) :
    IsSelfAdjoint (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]

private theorem inner_e1_0_self : ⟪e1_0, e1_0⟫_ℝ = 1 := by
  simp [e1_0]

private theorem erratum1_hessResidual_le (t : ℕ) :
    ‖phi1'' (proj0 (erratum1Seq t)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
        erratum1HTrial t‖ ≤
      |phi1'' (proj0 (erratum1Seq t)) - erratum1HTrialScalar t| := by
  rw [erratum1HTrial, ← sub_smul]
  exact opNorm_smul_id_fin1 _

private noncomputable def erratum1Trace : MCRMTrace erratum1Obj erratum1Config where
  x := erratum1Seq
  lam _ _ := 1
  σ _ := 1 / 100
  iAcc _ := 1
  gTrial t _ j := gradient (fun y ↦ erratum1Obj y j) (erratum1Seq t)
  hTrial t _ _ := erratum1HTrial t
  xTrial t _ := erratum1Seq (t + 1)
  lamTrial _ _ _ := 1
  hx0 := rfl
  hx1 := rfl
  hσ1 := rfl
  hstep_valid t ht k hk hkσ := by
    have hk1 : k = 1 := by
      by_cases hk0 : k = 0
      · subst hk0; norm_num [erratum1Config] at hkσ
      · omega
    subst hk1
    rw [isValidInnerStep_iff]
    refine ⟨hkσ, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · rw [gradResidual_def, sub_self, norm_zero]
      simp [erratum1Config]
    · fin_cases j
      rw [hessResidual_def, lift1D_hessianOp hasDerivAt_phi1 hasDerivAt_phi1',
        fin1_norm_eq_abs_proj0]
      refine (erratum1_hessResidual_le t).trans ?_
      match t with
      | 0 => omega
      | 1 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1'', erratum1Config]
      | 2 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1'', erratum1Config]
      | 3 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1'', erratum1Config]
      | n + 4 =>
        have hp : phi1'' (proj0 (erratum1Seq (n + 4))) - erratum1HTrialScalar (n + 4) = 0 := by
          norm_num [erratum1Seq, erratum1HTrialScalar, proj0, phi1'']
        rw [hp, abs_zero]
        exact mul_nonneg (by norm_num [erratum1Config]) (abs_nonneg _)
    · rw [isApproxKKTPair_iff]
      refine ⟨?_, fun _ ↦ zero_le_one, by simp, ?_⟩
      · rw [cubicModel_apply]
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        fin_cases j
        rw [cubicModelComp_apply, lift1D_gradient hasDerivAt_phi1, fin1_norm_eq_abs_proj0]
        match t with
        | 0 => omega
        | 1 =>
          simp only [erratum1Seq, erratum1HTrial, erratum1HTrialScalar, smul_apply,
            ContinuousLinearMap.id_apply, ← sub_smul, inner_smul_left, inner_smul_right,
            inner_e1_0_self, starRingEnd_apply, star_trivial]
          norm_num [proj0, e1_0, phi1', erratum1Config]
        | 2 =>
          simp only [erratum1Seq, erratum1HTrial, erratum1HTrialScalar, smul_apply,
            ContinuousLinearMap.id_apply, ← sub_smul, inner_smul_left, inner_smul_right,
            inner_e1_0_self, starRingEnd_apply, star_trivial]
          norm_num [proj0, e1_0, phi1', erratum1Config]
        | 3 =>
          simp only [erratum1Seq, erratum1HTrial, erratum1HTrialScalar, smul_apply,
            ContinuousLinearMap.id_apply, zero_sub, inner_neg_right, inner_smul_left,
            inner_smul_right, inner_e1_0_self, starRingEnd_apply, star_trivial]
          norm_num [proj0, e1_0, phi1', erratum1Config]
        | n + 4 => simp [erratum1Seq]
      · rw [Fin.sum_univ_one, one_smul]
        have hg_cub := (hasGradientAt_cubicModelComp
          (fun j ↦ gradient (fun y ↦ erratum1Obj y j) (erratum1Seq t))
          (fun _ ↦ erratum1HTrial t) (erratum1Seq t)
          (erratum1Config.α ^ 1 * (1 / 100 : ℝ)) 0 (erratum1Seq (t + 1))).gradient
        rw [hg_cub, lift1D_gradient hasDerivAt_phi1, erratum1HTrial,
          (isSelfAdjoint_smul_id_fin1 (erratum1HTrialScalar t)).adjoint_eq,
          fin1_norm_eq_abs_proj0, fin1_norm_eq_abs_proj0]
        match t with
        | 0 => omega
        | 1 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1', erratum1Config]
        | 2 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1', erratum1Config]
        | 3 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1', erratum1Config]
        | n + 4 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1', erratum1Config]
  hstep_i_ge _ _ := by norm_num [erratum1Config]
  hstep_accept t ht := by
    rw [isLineSearchAccepted_iff]
    intro j
    fin_cases j
    dsimp only
    change (erratum1Config.α ^ 1 * (1 / 100 : ℝ) / 12 : ℝ) *
          ‖erratum1Seq (t + 1) - erratum1Seq t‖ ^ 3 -
        ((1 / 100 : ℝ) / 12 : ℝ) * ‖erratum1Seq t - erratum1Seq (t - 1)‖ ^ 3 ≤
      erratum1Obj (erratum1Seq t) 0 - erratum1Obj (erratum1Seq (t + 1)) 0
    rw [fin1_norm_eq_abs_proj0, fin1_norm_eq_abs_proj0]
    match t with
    | 0 => omega
    | 1 => norm_num [erratum1Obj, phi1, erratum1Seq, proj0, e1_0, erratum1Config]
    | 2 => norm_num [erratum1Obj, phi1, erratum1Seq, proj0, e1_0, erratum1Config]
    | 3 => norm_num [erratum1Obj, phi1, erratum1Seq, proj0, e1_0, erratum1Config]
    | n + 4 =>
      have h1 : proj0 (erratum1Seq (n + 5) - erratum1Seq (n + 4)) = 0 := by simp [erratum1Seq]
      have h2 : erratum1Obj (erratum1Seq (n + 4)) 0 - erratum1Obj (erratum1Seq (n + 5)) 0 = 0 := by
        simp [erratum1Seq, erratum1Obj]
      rw [h1, h2, abs_zero, zero_pow three_ne_zero, mul_zero, zero_sub]
      have hnn : 0 ≤
          (1 / 100 / 12 : ℝ) * |proj0 (erratum1Seq (n + 4) - erratum1Seq (n + 4 - 1))| ^ 3 :=
        mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg _) 3)
      linarith
  hstep_reject _ _ k hk hkσ := by
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num [erratum1Config] at hkσ
  hx_next _ _ := rfl
  hlam_next _ _ := rfl
  hσ_next _ _ := by norm_num [erratum1Config]

/-- Counterexample showing that the initial-margin level-set hypothesis `HasPaperA3` at `t₀ = 2`
(which uses `(σ₁ / 12) * ‖x₁ - x₀‖^3` instead of `(σ_{t₀} / 12) * ‖x_{t₀} - x_{t₀ - 1}‖^3`) does
not imply `μ * ‖v‖^2 ≤ ⟪hessianOp (F · j) (x_t) v, v⟫_ℝ` for all `t ≥ t₀`, even when
`HasLipschitzHessian`, `HasLowerBound`, `cfg.x₀ ≠ cfg.x₁`, and `HasLocalInexactCondition` all hold
jointly on a smooth objective over `EuclideanSpace ℝ (Fin 1)`. -/
theorem erratum_paperA3_not_implies_hessianOp_ge_of_t0_gt_one :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) (L_vec F_star : Fin 1 → ℝ)
      (cfg : MCRMConfig 1 1) (tr : MCRMTrace F cfg) (ζ : ℝ),
      cfg.x₀ ≠ cfg.x₁ ∧
        HasLipschitzHessian F L_vec ∧
        HasLowerBound F F_star ∧
        HasPaperA3 F tr.x cfg.x₀ cfg.x₁ cfg.σ₁ 1 2 ∧
        HasLocalInexactCondition tr ζ ∧
        ¬ ∀ t ≥ 2, ∀ j : Fin 1, ∀ v : EuclideanSpace ℝ (Fin 1),
          (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) (tr.x t) v, v⟫_ℝ := by
  refine ⟨erratum1Obj, fun _ ↦ 24, fun _ ↦ 0, erratum1Config, erratum1Trace, 1000, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro heq
    have h := congrArg proj0 heq
    norm_num [erratum1Config, erratum1Seq, proj0, e1_0] at h
  · exact lift1D_hasLipschitzHessian (by norm_num) contDiff_phi1 hasDerivAt_phi1 hasDerivAt_phi1'
      lipschitz_phi1''
  · rw [hasLowerBound_iff]
    intro _ y
    unfold erratum1Obj phi1
    positivity
  · rw [hasPaperA3_iff]
    refine ⟨zero_lt_one, by omega, fun j y hy v ↦ ?_⟩
    fin_cases j
    have hdx0 : ‖erratum1Config.x₁ - erratum1Config.x₀‖ = 1 / 10 := by
      rw [fin1_norm_eq_abs_proj0]; norm_num [erratum1Config, erratum1Seq, proj0, e1_0]
    rw [hdx0] at hy
    change phi1 (proj0 y) ≤ phi1 (proj0 (erratum1Seq 2)) + _ at hy
    have hval2 : phi1 (proj0 (erratum1Seq 2)) + 1 / 100 / 12 * (1 / 10) ^ 3 ≤ 1 / 50 := by
      norm_num [phi1, erratum1Seq, proj0, e1_0, erratum1Config]
    have hphi_le : phi1 (proj0 y) ≤ 1 / 50 := hy.trans hval2
    have hs_sq : (proj0 y) ^ 2 ≤ 1 / 49 := by
      unfold phi1 at hphi_le
      have hden_pos : 0 < 1 + (proj0 y) ^ 2 := by positivity
      have h1 : (proj0 y) ^ 2 / (1 + (proj0 y) ^ 2) ≤ 1 / 50 := by
        linarith [sq_nonneg (proj0 y)]
      rw [div_le_iff₀ hden_pos] at h1
      linarith
    have hphi2_ge : 1 ≤ phi1'' (proj0 y) := by
      unfold phi1''
      have hden_pos : 0 < (1 + (proj0 y) ^ 2) ^ 3 := by positivity
      have hden_le : (1 + (proj0 y) ^ 2) ^ 3 ≤ (50 / 49 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hnum_ge : 92 / 49 ≤ 2 - 6 * (proj0 y) ^ 2 := by linarith
      have hfrac : (92 / 49 : ℝ) / (50 / 49 : ℝ) ^ 3 ≤
          (2 - 6 * (proj0 y) ^ 2) / (1 + (proj0 y) ^ 2) ^ 3 := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        have hnn : 0 ≤ 2 - 6 * (proj0 y) ^ 2 := by linarith
        nlinarith
      linarith [show (1 : ℝ) ≤ 1 / 10 + (92 / 49 : ℝ) / (50 / 49 : ℝ) ^ 3 by norm_num]
    rw [lift1D_hessianOp hasDerivAt_phi1 hasDerivAt_phi1', smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hphi2_ge (sq_nonneg _)
  · rw [hasLocalInexactCondition_iff]
    refine ⟨by norm_num, fun t ht k hk hkσ ↦ ?_⟩
    have hk1 : k = 1 := by
      by_cases hk0 : k = 0
      · subst hk0; norm_num [erratum1Config, erratum1Trace] at hkσ
      · change k ≤ 1 at hk; omega
    subst hk1
    refine ⟨fun _ ↦ rfl, fun j ↦ ?_⟩
    fin_cases j
    change ‖hessResidual erratum1Obj (fun _ ↦ erratum1HTrial t) (erratum1Seq t) 0‖ ≤ _
    rw [hessResidual_def, lift1D_hessianOp hasDerivAt_phi1 hasDerivAt_phi1']
    have hg_eq : ‖erratum1Trace.gSeq t‖ = |phi1' (proj0 (erratum1Seq t))| := by
      rw [MCRMTrace.gSeq_apply, Fin.sum_univ_one]
      change ‖(1 : ℝ) • gradient (fun y ↦ erratum1Obj y 0) (erratum1Seq t)‖ = _
      rw [one_smul, lift1D_gradient hasDerivAt_phi1, norm_smul, Real.norm_eq_abs]
      simp [e1_0]
    rw [hg_eq]
    change _ ≤ erratum1Config.κHBar / erratum1Config.α ^ ((1 : ℤ) - 1) *
      min ‖erratum1Seq t - erratum1Seq (t - 1)‖ (1000 * |phi1' (proj0 (erratum1Seq t))|)
    rw [fin1_norm_eq_abs_proj0]
    refine (erratum1_hessResidual_le t).trans ?_
    match t with
    | 0 => omega
    | 1 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1'', phi1', erratum1Config]
    | 2 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1'', phi1', erratum1Config]
    | 3 => norm_num [erratum1Seq, erratum1HTrialScalar, proj0, e1_0, phi1'', phi1', erratum1Config]
    | n + 4 =>
      have hp : phi1'' (proj0 (erratum1Seq (n + 4))) - erratum1HTrialScalar (n + 4) = 0 := by
        norm_num [erratum1Seq, erratum1HTrialScalar, proj0, phi1'']
      rw [hp, abs_zero]
      have hnn : 0 ≤ min |proj0 (erratum1Seq (n + 4) - erratum1Seq (n + 3))|
          (1000 * |phi1' (proj0 (erratum1Seq (n + 4)))|) :=
        le_min (abs_nonneg _) (by positivity)
      exact mul_nonneg (by norm_num [erratum1Config]) hnn
  · push Not
    refine ⟨3, by omega, 0, e1_0, ?_⟩
    change ⟪hessianOp (fun z ↦ erratum1Obj z 0) (erratum1Seq 3) e1_0, e1_0⟫_ℝ < 1 * ‖e1_0‖ ^ 2
    rw [lift1D_hessianOp hasDerivAt_phi1 hasDerivAt_phi1', smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    have hn1 : ‖e1_0‖ = 1 := by simp [e1_0]
    rw [hn1]
    norm_num [erratum1Seq, proj0, e1_0, phi1'']

/-! ### 3. Sharpness of `n * L_j * h` on `fwdFourPtFDMatrix` (Exceeding `(2 * n * L_j / 3) * h`) -/

private noncomputable def phi2 (s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * s ^ 2 * |s|

private noncomputable def phi2' (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s * |s|

private theorem hasDerivAt_phi2' (s : ℝ) : HasDerivAt phi2' |s| s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : phi2' =ᶠ[𝓝 s] fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2 := by
      filter_upwards [gt_mem_nhds hs] with t ht
      simp only [phi2', abs_of_neg ht]
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2) (-s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ)) using 1
      ring
    rw [abs_of_neg hs]
    exact hd.congr_of_eventuallyEq heq
  · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos zero_lt_two hε)] with t ht _
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero]
    simp only [phi2', zero_add, mul_zero, zero_mul, sub_zero, smul_eq_mul]
    by_cases ht0 : t = 0
    · subst ht0; simp [hε]
    · have habs : |t⁻¹ * (1 / 2 * t * |t|)| = (1 / 2 : ℝ) * |t| := by
        have h1 : t⁻¹ * (1 / 2 * t * |t|) = (1 / 2 : ℝ) * |t| := by field_simp [ht0]
        rw [h1, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [habs]
      linarith
  · have heq : phi2' =ᶠ[𝓝 s] fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 := by
      filter_upwards [lt_mem_nhds hs] with t ht
      simp only [phi2', abs_of_pos ht]
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) s s := by
      convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1
      ring
    rw [abs_of_pos hs]
    exact hd.congr_of_eventuallyEq heq

private theorem hasDerivAt_phi2 (s : ℝ) : HasDerivAt phi2 (phi2' s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : phi2 =ᶠ[𝓝 s] fun t : ℝ ↦ -(1 / 6 : ℝ) * t ^ 3 := by
      filter_upwards [gt_mem_nhds hs] with t ht
      simp only [phi2, abs_of_neg ht]
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 / 6 : ℝ) * t ^ 3) (-(1 / 2 : ℝ) * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul (-(1 / 6 : ℝ)) using 1
      ring
    have hp : phi2' s = -(1 / 2 : ℝ) * s ^ 2 := by simp only [phi2', abs_of_neg hs]; ring
    rw [hp]
    exact hd.congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_inf_principal.mpr ?_
    have hrad : 0 < min 1 (6 * ε) := lt_min zero_lt_one (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with t ht _
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht1 : |t| < 1 := ht.trans_le (min_le_left _ _)
    have ht6 : |t| < 6 * ε := ht.trans_le (min_le_right _ _)
    simp only [phi2, phi2', zero_add, sq, mul_zero, zero_mul, sub_zero, smul_eq_mul, Real.dist_eq]
    by_cases ht0 : t = 0
    · subst ht0; simp [hε]
    · have habs : |t⁻¹ * (1 / 6 * (t * t) * |t|)| = (1 / 6 : ℝ) * (|t| * |t|) := by
        have h1 : t⁻¹ * (1 / 6 * (t * t) * |t|) = (1 / 6 : ℝ) * (t * |t|) := by field_simp [ht0]
        rw [h1, abs_mul, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      rw [habs]
      nlinarith [abs_nonneg t]
  · have heq : phi2 =ᶠ[𝓝 s] fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ 3 := by
      filter_upwards [lt_mem_nhds hs] with t ht
      simp only [phi2, abs_of_pos ht]
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ 3) ((1 / 2 : ℝ) * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul (1 / 6 : ℝ) using 1
      ring
    have hp : phi2' s = (1 / 2 : ℝ) * s ^ 2 := by simp only [phi2', abs_of_pos hs]; ring
    rw [hp]
    exact hd.congr_of_eventuallyEq heq

private theorem contDiff_phi2 : ContDiff ℝ 2 phi2 := by
  have hc1 : ContDiff ℝ 1 phi2' := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_phi2' s).differentiableAt, ?_⟩
    have hd_eq : deriv phi2' = abs := funext fun s ↦ (hasDerivAt_phi2' s).deriv
    rw [hd_eq]
    exact continuous_abs
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_phi2 s).differentiableAt, by simp, ?_⟩
  have hd_eq : deriv phi2 = phi2' := funext fun s ↦ (hasDerivAt_phi2 s).deriv
  rw [hd_eq]
  exact hc1

private noncomputable abbrev erratum2Obj (x : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : ℝ :=
  phi2 (proj0 x)

/-- Counterexample showing that on `F(x) = (1 / 6) x_0^2 |x_0|` (`n = 1, m = 1`), both
`HasLipschitzHessian` (`L_vec = 1`) and `HasLowerBound` (`F_star = 0`) hold, yet at `x = 0, h = 1`
the symmetrized forward four-point stencil `fwdFourPtFDMatrix` has residual norm
`1 > (2 * 1 * 1 / 3) * 1 = 2 / 3`, demonstrating sharpness of the bound `n * L_vec j * h = 1`
established in `norm_hessResidual_fwdFourPtFD_le`. -/
theorem erratum_fwdFourPtFD_exceeds_two_thirds_bound :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) (L_vec F_star : Fin 1 → ℝ),
      HasLipschitzHessian F L_vec ∧
        HasLowerBound F F_star ∧
        (2 * (1 : ℝ) * L_vec 0 / 3) * 1 <
          ‖hessResidual F (symmetrizeFDMatrix (fwdFourPtFDMatrix F 1 0)) 0 0‖ := by
  refine ⟨erratum2Obj, fun _ ↦ 1, fun _ ↦ 0, ?_, ?_, ?_⟩
  · exact lift1D_hasLipschitzHessian zero_le_one contDiff_phi2 hasDerivAt_phi2 hasDerivAt_phi2'
      fun s t ↦ by simpa only [one_mul] using abs_abs_sub_abs_le_abs_sub s t
  · rw [hasLowerBound_iff]
    intro _ y
    unfold erratum2Obj phi2
    positivity
  · have hH0 : hessianOp (fun y ↦ erratum2Obj y 0) 0 = 0 := by
      rw [lift1D_hessianOp hasDerivAt_phi2 hasDerivAt_phi2']
      simp [proj0]
    have happly :
        (hessResidual erratum2Obj (symmetrizeFDMatrix (fwdFourPtFDMatrix erratum2Obj 1 0)) 0 0)
            e1_0 = -e1_0 := by
      rw [hessResidual_def, hH0, zero_sub, neg_apply, symmetrizeFDMatrix_apply]
      ext i
      fin_cases i
      simp only [toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
        fwdFourPtFDMatrix_apply, WithLp.ofLp_neg, Pi.neg_apply]
      norm_num [erratum2Obj, phi2, proj0, e1_0]
    have hop_ge :
        1 ≤ ‖hessResidual erratum2Obj (symmetrizeFDMatrix (fwdFourPtFDMatrix erratum2Obj 1 0))
          0 0‖ := by
      have h := ContinuousLinearMap.le_opNorm
        (hessResidual erratum2Obj (symmetrizeFDMatrix (fwdFourPtFDMatrix erratum2Obj 1 0)) 0 0)
        e1_0
      have hn1 : ‖e1_0‖ = 1 := by simp [e1_0]
      rw [happly, norm_neg, hn1, mul_one] at h
      exact h
    linarith

/-! ### 4. Counterexample to Final-Column Index Typo in Central Gradient Differences -/

/-- Matrix transcribing the printed central gradient-difference formula in which the final column
(`k.val + 1 = n`) subtracts `∇ F_j(x - h e_0)` rather than `∇ F_j(x - h e_k)`. -/
noncomputable def literalPaperCentralGradFDMatrix {n m : ℕ} [NeZero n]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    let kMinus : Fin n := if k.val + 1 = n then ⟨0, NeZero.pos n⟩ else k
    ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
      gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single kMinus (1 : ℝ))).ofLp i) / (2 * h)

/-- Definitional unfolding of `literalPaperCentralGradFDMatrix`. -/
theorem literalPaperCentralGradFDMatrix_def {n m : ℕ} [NeZero n]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    literalPaperCentralGradFDMatrix F h x j = Matrix.of fun i k ↦
      let kMinus : Fin n := if k.val + 1 = n then ⟨0, NeZero.pos n⟩ else k
      ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
        gradient (fun y ↦ F y j) (x - h • EuclideanSpace.single kMinus (1 : ℝ))).ofLp i) /
        (2 * h) := by
  rfl

/-- Entry evaluation of `literalPaperCentralGradFDMatrix`. -/
@[simp, grind =]
theorem literalPaperCentralGradFDMatrix_apply {n m : ℕ} [NeZero n]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i k : Fin n) :
    literalPaperCentralGradFDMatrix F h x j i k =
      ((gradient (fun y ↦ F y j) (x + h • EuclideanSpace.single k (1 : ℝ)) -
        gradient (fun y ↦ F y j)
          (x - h • EuclideanSpace.single
            (if k.val + 1 = n then ⟨0, NeZero.pos n⟩ else k) (1 : ℝ))).ofLp i) / (2 * h) := by
  rfl

private noncomputable abbrev erratum3QuadObj (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private theorem gradient_erratum3QuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ erratum3QuadObj y 0) x = x := by
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  exact hg.gradient

private theorem hessianOp_erratum3QuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    hessianOp (fun y ↦ erratum3QuadObj y 0) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hge : gradient (fun y ↦ erratum3QuadObj y 0) = id := funext gradient_erratum3QuadObj
  rw [hessianOp_def, hge]
  exact (hasFDerivAt_id x).fderiv

/-- Counterexample showing that on `F(x) = (1 / 2) ‖x‖^2` over `EuclideanSpace ℝ (Fin 2)`
(`n = 2, m = 1`), both `HasLipschitzHessian` (`L_vec = 0`) and `HasLowerBound` (`F_star = 0`) hold,
yet at `x = 0, h = 1` the matrix `literalPaperCentralGradFDMatrix` has residual norm
`≥ 1 / 4 > 0 = (√2 * L_vec 0 / 2) * 1`, whereas `centralGradFDMatrix` satisfies
`‖hessResidual F (symmetrizeFDMatrix (centralGradFDMatrix F h x)) x j‖ ≤ (√n * L_vec j / 2) * h`. -/
theorem erratum_literal_centralGradFD_col_typo :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (L_vec F_star : Fin 1 → ℝ),
      HasLipschitzHessian F L_vec ∧
        HasLowerBound F F_star ∧
        (Real.sqrt 2 * L_vec 0 / 2) * 1 <
          ‖hessResidual F (symmetrizeFDMatrix (literalPaperCentralGradFDMatrix F 1 0)) 0 0‖ := by
  refine ⟨erratum3QuadObj, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, ?_⟩
  · rw [hasLipschitzHessian_iff]
    intro j
    fin_cases j
    dsimp only
    refine ⟨contDiff_const.mul (contDiff_norm_sq ℝ), le_rfl, fun y z ↦ ?_⟩
    rw [hessianOp_erratum3QuadObj, hessianOp_erratum3QuadObj, sub_self, norm_zero, zero_mul]
  · rw [hasLowerBound_iff]
    intro _ y
    unfold erratum3QuadObj
    positivity
  · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let v :=
      (hessResidual erratum3QuadObj (symmetrizeFDMatrix
        (literalPaperCentralGradFDMatrix erratum3QuadObj 1 0)) 0 0) e0
    have hv1 : v.ofLp 1 = -1 / 4 := by
      simp only [v, hessResidual_def, hessianOp_erratum3QuadObj, sub_apply,
        ContinuousLinearMap.id_apply, symmetrizeFDMatrix_apply, toEuclideanCLM_apply,
        WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
        literalPaperCentralGradFDMatrix_apply, gradient_erratum3QuadObj]
      simp [e0]
      norm_num
    have hv_norm : 1 / 4 ≤ ‖v‖ := by
      have hsq : (1 / 4 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv1]
        simp only [Real.norm_eq_abs]
        have h14 : |(-1 / 4 : ℝ)| = 1 / 4 := by norm_num
        rw [h14]
        nlinarith [sq_nonneg |v.ofLp 0|]
      nlinarith [norm_nonneg v]
    have hop_ge :
        1 / 4 ≤ ‖hessResidual erratum3QuadObj
          (symmetrizeFDMatrix (literalPaperCentralGradFDMatrix erratum3QuadObj 1 0)) 0 0‖ := by
      have h := ContinuousLinearMap.le_opNorm
        (hessResidual erratum3QuadObj
          (symmetrizeFDMatrix (literalPaperCentralGradFDMatrix erratum3QuadObj 1 0)) 0 0) e0
      have he0 : ‖e0‖ = 1 := by simp [e0]
      rw [he0, mul_one] at h
      exact hv_norm.trans h
    have hzero : (Real.sqrt 2 * (0 : ℝ) / 2) * 1 = 0 := by ring
    linarith

end Papers.arxiv_2506_08181
