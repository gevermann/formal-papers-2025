module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Optimal Control for Transformer
   Architectures: Enhancing Generalization, Robustness and Efficiency", arXiv:2505.13499 (v1),
   https://arxiv.org/abs/2505.13499v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13499.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Softmax Contraction and Terminal Loss Regularity

This module formalizes the terminal loss regularity and gradient Lipschitz properties for
`arXiv:2505.13499v1` under standard Lean axioms:

1. **Softmax Euclidean $1$-Lipschitzness**: global smoothness, explicit Jacobian, operator-norm
   bound $\le 1$, and Euclidean $1$-Lipschitzness of `softmaxVec`.
2. **Regression and classification loss regularity**: nonnegativity, global convexity, $C^2$
   smoothness, gradient formulas, output-map Lipschitzness, and joint gradient Lipschitz bounds with
   constants $\|\boldsymbol{\psi}_o\|_2^2$ and $\|\boldsymbol{\psi}_o\|_2$ for both regression and
   classification / next-token prediction losses.

## Main declarations

- `Papers.arxiv_2505_13499.contDiff_logSumExpVec`,
  `Papers.arxiv_2505_13499.convexOn_logSumExpVec`,
  `Papers.arxiv_2505_13499.contDiff_softmaxVec`,
  `Papers.arxiv_2505_13499.gradient_logSumExpVec`,
  `Papers.arxiv_2505_13499.softmaxJacobian`,
  `Papers.arxiv_2505_13499.lipschitzWith_one_softmaxVec`,
  `Papers.arxiv_2505_13499.norm_softmaxVec_sub_le`
- `Papers.arxiv_2505_13499.regressionLoss_nonneg`,
  `Papers.arxiv_2505_13499.convexOn_regressionLoss`,
  `Papers.arxiv_2505_13499.contDiff_regressionLoss`,
  `Papers.arxiv_2505_13499.gradient_regressionLoss`,
  `Papers.arxiv_2505_13499.lipschitzWith_regressionOutput`,
  `Papers.arxiv_2505_13499.lemma_lipschitz_regression`
- `Papers.arxiv_2505_13499.classificationLoss_eq_neg_inner_add_logSumExp`,
  `Papers.arxiv_2505_13499.classificationLoss_nonneg`,
  `Papers.arxiv_2505_13499.convexOn_classificationLoss`,
  `Papers.arxiv_2505_13499.contDiff_classificationLoss`,
  `Papers.arxiv_2505_13499.gradient_classificationLoss`,
  `Papers.arxiv_2505_13499.lipschitzWith_classificationOutput`,
  `Papers.arxiv_2505_13499.lemma_lipschitz_classification`

## Source correspondence

- `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`):
  Appendix F.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_13499

open Finset Function Real
open scoped NNReal Matrix

/-! ### 1. Smoothness, Jacobian, and Euclidean $1$-Lipschitzness of `softmaxVec` -/

/-- The Euclidean `logSumExpVec` functional is $C^\infty$ (and $C^n$ for all `n : WithTop ℕ∞`) on
`EuclideanSpace ℝ (Fin c)` for every dimension `c : ℕ`. -/
theorem contDiff_logSumExpVec {c : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (logSumExpVec (m := c)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hzero : logSumExpVec (m := 0) = fun _ ↦ 0 := by
      ext z
      rw [logSumExpVec_def]
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
      rw [hempty, Finset.logSumExp_empty]
    rw [hzero]
    exact contDiff_const
  · have : NeZero c := ⟨hc⟩
    have hs : (Finset.univ : Finset (Fin c)).Nonempty := Finset.univ_nonempty
    have heq : logSumExpVec (m := c) = fun z : EuclideanSpace ℝ (Fin c) ↦
        Real.log (∑ i : Fin c, Real.exp (z.ofLp i)) := by
      ext z
      rw [logSumExpVec_def, Finset.logSumExp_def]
    rw [heq]
    refine ContDiff.log ?_ (fun z ↦ (Finset.sum_exp_pos hs z.ofLp).ne')
    exact ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).exp

/-- Global convexity of `logSumExpVec` on `EuclideanSpace ℝ (Fin c)` for every `c : ℕ`. -/
theorem convexOn_logSumExpVec {c : ℕ} :
    ConvexOn ℝ Set.univ (logSumExpVec (m := c)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hzero : logSumExpVec (m := 0) = fun _ ↦ 0 := by
      ext z
      rw [logSumExpVec_def]
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
      rw [hempty, Finset.logSumExp_empty]
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · have : NeZero c := ⟨hc⟩
    have hs : (Finset.univ : Finset (Fin c)).Nonempty := Finset.univ_nonempty
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    rw [logSumExpVec_def, logSumExpVec_def, logSumExpVec_def]
    exact (Finset.convexOn_univ_logSumExp hs).2 trivial trivial ha hb hab

/-- The Euclidean `softmaxVec` mapping is smooth of every order `n : WithTop ℕ∞` on
`EuclideanSpace ℝ (Fin c)` for every dimension `c : ℕ`. -/
theorem contDiff_softmaxVec {c : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (softmaxVec (m := c)) := by
  rw [contDiff_euclidean]
  intro i
  have hs : (Finset.univ : Finset (Fin c)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have heq : (fun z : EuclideanSpace ℝ (Fin c) ↦ (softmaxVec z).ofLp i) =
      fun z ↦ Real.exp (z.ofLp i) / ∑ j : Fin c, Real.exp (z.ofLp j) := by
    ext z
    rw [ofLp_softmaxVec_apply, Finset.softmax_apply]
  rw [heq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).exp.div
    (ContDiff.sum fun j _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).exp)
    (fun z ↦ (Finset.sum_exp_pos hs z.ofLp).ne')

/-- Fréchet derivative of `logSumExpVec` on `EuclideanSpace ℝ (Fin c)`: for every `c : ℕ`, the
Fréchet derivative at `z` is the Riesz dual of `softmaxVec z`. -/
theorem hasFDerivAt_logSumExpVec {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) :
    HasFDerivAt (logSumExpVec (m := c))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (softmaxVec z)) z := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hzero : logSumExpVec (m := 0) = fun _ ↦ 0 := by
      ext w
      rw [logSumExpVec_def]
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
      rw [hempty, Finset.logSumExp_empty]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 0)) (softmaxVec z) = 0 := by
      ext v
      exact Subsingleton.elim v 0 ▸ map_zero _
    rw [hzero, hdual]
    exact hasFDerivAt_const (0 : ℝ) z
  · have : NeZero c := ⟨hc⟩
    have hs : (Finset.univ : Finset (Fin c)).Nonempty := Finset.univ_nonempty
    have heq : logSumExpVec (m := c) = fun w : EuclideanSpace ℝ (Fin c) ↦
        Real.log (∑ j : Fin c, Real.exp (w.ofLp j)) := by
      ext w
      rw [logSumExpVec_def, Finset.logSumExp_def]
    rw [heq]
    have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin c) ↦ ∑ j : Fin c, Real.exp (w.ofLp j))
        (∑ j : Fin c, Real.exp (z.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) z := by
      simpa using HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin c))) ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := z)).exp
    refine (hsum.log (Finset.sum_exp_pos hs z.ofLp).ne').congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, ofLp_softmaxVec_apply, Finset.softmax_apply, EuclideanSpace.coe_proj,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Gradient of `logSumExpVec` at `z : EuclideanSpace ℝ (Fin c)` equals `softmaxVec z`. -/
theorem gradient_logSumExpVec {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) :
    gradient (logSumExpVec (m := c)) z = softmaxVec z :=
  HasGradientAt.gradient (hasFDerivAt_logSumExpVec z)

/-- Explicit Jacobian continuous linear map of `softmaxVec` at `z : EuclideanSpace ℝ (Fin c)`:
its $i$-th coordinate along $v$ is $p_i (v_i - \langle p, v \rangle)$ for
$p = \mathrm{softmax}(z)$. -/
def softmaxJacobian {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) :
    EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin c) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin c ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin c ↦
      ((softmaxVec z).ofLp i) •
        (EuclideanSpace.proj (𝕜 := ℝ) i -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (softmaxVec z)))

@[simp]
theorem ofLp_softmaxJacobian_apply {c : ℕ} (z v : EuclideanSpace ℝ (Fin c)) (i : Fin c) :
    (softmaxJacobian z v).ofLp i =
      (softmaxVec z).ofLp i *
        (v.ofLp i - ∑ j : Fin c, (softmaxVec z).ofLp j * v.ofLp j) := by
  change (((ContinuousLinearMap.pi fun k : Fin c ↦
    ((softmaxVec z).ofLp k) •
      (EuclideanSpace.proj (𝕜 := ℝ) k -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (softmaxVec z))) v) i) = _
  simp only [ContinuousLinearMap.pi_apply, smul_apply, sub_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, EuclideanSpace.coe_proj]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Fréchet derivative of `softmaxVec` at `z` is `softmaxJacobian z`. -/
theorem hasFDerivAt_softmaxVec {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) :
    HasFDerivAt (softmaxVec (m := c)) (softmaxJacobian z) z := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hs : (Finset.univ : Finset (Fin c)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hcoord : (fun w : EuclideanSpace ℝ (Fin c) ↦ (softmaxVec w).ofLp i) =
      fun w ↦ Real.exp (w.ofLp i - logSumExpVec w) := by
    ext w
    rw [ofLp_softmaxVec_apply, logSumExpVec_def, ← Finset.log_softmax hs w.ofLp i,
      Real.exp_log (Finset.softmax_pos hs w.ofLp i)]
  have hcomp : PiLp.proj 2 (fun _ : Fin c ↦ ℝ) i ∘L softmaxJacobian z =
      ((softmaxVec z).ofLp i) •
        (EuclideanSpace.proj i -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (softmaxVec z)) := by
    ext v
    simp [softmaxJacobian, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]
  rw [hcoord, hcomp]
  have hsub := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)).sub
    (hasFDerivAt_logSumExpVec z)
  have hexp : Real.exp (z.ofLp i - logSumExpVec z) = (softmaxVec z).ofLp i := by
    rw [ofLp_softmaxVec_apply, logSumExpVec_def, ← Finset.log_softmax hs z.ofLp i,
      Real.exp_log (Finset.softmax_pos hs z.ofLp i)]
  simpa [hexp] using hsub.exp

/-- Pointwise operator-norm bound `‖fderiv ℝ softmaxVec z‖ ≤ 1` on `EuclideanSpace ℝ (Fin c)` for
every `c : ℕ`. -/
theorem norm_fderiv_softmaxVec_le_one {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) :
    ‖fderiv ℝ (softmaxVec (m := c)) z‖ ≤ 1 := by
  rw [(hasFDerivAt_softmaxVec z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · have hv0 : softmaxJacobian z v = 0 := Subsingleton.elim _ _
    simp [hv0]
  · have : NeZero c := ⟨hc⟩
    have hs : (Finset.univ : Finset (Fin c)).Nonempty := Finset.univ_nonempty
    let p : Fin c → ℝ := (Finset.univ : Finset (Fin c)).softmax z.ofLp
    let vbar : ℝ := ∑ j : Fin c, p j * v.ofLp j
    have hp0 (i : Fin c) : 0 ≤ p i := Finset.softmax_nonneg _ _ i
    have hp1 (i : Fin c) : p i ≤ 1 := Finset.softmax_le_one _ (Finset.mem_univ i)
    have hpsum : ∑ i : Fin c, p i = 1 := Finset.sum_softmax hs z.ofLp
    have hsq : ‖softmaxJacobian z v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      calc
        ‖softmaxJacobian z v‖ ^ 2
          = ∑ i : Fin c, (p i * (v.ofLp i - vbar)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs, ofLp_softmaxJacobian_apply]
              simp [p, vbar]
        _ ≤ ∑ i : Fin c, p i * (v.ofLp i - vbar) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hp_sq : p i ^ 2 ≤ p i := by nlinarith [hp0 i, hp1 i]
              calc
                (p i * (v.ofLp i - vbar)) ^ 2 = p i ^ 2 * (v.ofLp i - vbar) ^ 2 := by ring
                _ ≤ p i * (v.ofLp i - vbar) ^ 2 :=
                      mul_le_mul_of_nonneg_right hp_sq (sq_nonneg _)
        _ = (∑ i : Fin c, p i * v.ofLp i ^ 2) - vbar ^ 2 := by
              have hexpand : ∑ i : Fin c, p i * (v.ofLp i - vbar) ^ 2 =
                  (∑ i : Fin c, p i * v.ofLp i ^ 2) -
                    2 * vbar * (∑ i : Fin c, p i * v.ofLp i) +
                    vbar ^ 2 * (∑ i : Fin c, p i) := by
                calc
                  ∑ i : Fin c, p i * (v.ofLp i - vbar) ^ 2
                    = ∑ i : Fin c,
                        (p i * v.ofLp i ^ 2 - 2 * vbar * (p i * v.ofLp i) +
                          vbar ^ 2 * p i) :=
                        Finset.sum_congr rfl fun _ _ ↦ by ring
                  _ = (∑ i : Fin c, p i * v.ofLp i ^ 2) -
                        2 * vbar * (∑ i : Fin c, p i * v.ofLp i) +
                        vbar ^ 2 * (∑ i : Fin c, p i) := by
                        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [hexpand, hpsum]
              change (∑ i : Fin c, p i * v.ofLp i ^ 2) - 2 * vbar * vbar + vbar ^ 2 * 1 = _
              ring
        _ ≤ ∑ i : Fin c, p i * v.ofLp i ^ 2 := sub_le_self _ (sq_nonneg vbar)
        _ ≤ ∑ i : Fin c, v.ofLp i ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_of_le_one_left (sq_nonneg _) (hp1 i)
        _ = ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hsq, norm_nonneg (softmaxJacobian z v), norm_nonneg v]

/-- Euclidean $1$-Lipschitzness of `softmaxVec` on `EuclideanSpace ℝ (Fin c)` for every dimension
`c : ℕ`. -/
theorem lipschitzWith_one_softmaxVec {c : ℕ} :
    LipschitzWith 1 (softmaxVec (m := c)) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_softmaxVec (n := 1)).differentiable (by simp)) fun z ↦ ?_
  exact NNReal.coe_le_coe.mp (by simpa using norm_fderiv_softmaxVec_le_one z)

/-- Norm contraction inequality for `softmaxVec`:
$\|\mathrm{Softmax}(\mathbf{z}_1) - \mathrm{Softmax}(\mathbf{z}_2)\|_2 \le
\|\mathbf{z}_1 - \mathbf{z}_2\|_2$ for every `c : ℕ`. -/
theorem norm_softmaxVec_sub_le {c : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin c)) :
    ‖softmaxVec z₁ - softmaxVec z₂‖ ≤ ‖z₁ - z₂‖ := by
  simpa [dist_eq_norm] using lipschitzWith_one_softmaxVec.dist_le_mul z₁ z₂

/-! ### 2. Regression Loss Regularity, Gradient, and Lipschitz Bounds -/

/-- Adjointness of `outputLin ψ_o` and `outputLin (ψ_oᵀ)` with respect to the Euclidean inner
product: $\langle \mathbf{z}, \boldsymbol{\psi}_o \mathbf{x} \rangle =
\langle \boldsymbol{\psi}_o^\top \mathbf{z}, \mathbf{x} \rangle$. -/
theorem inner_outputLin_right {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    [DecidableEq c] (ψ_o : Matrix c m ℝ) (z : EuclideanSpace ℝ c) (x : EuclideanSpace ℝ m) :
    inner ℝ z (outputLin ψ_o x) = inner ℝ (outputLin (ψ_oᵀ) z) x := by
  simp only [PiLp.inner_apply, ofLp_outputLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  calc
    ∑ i : c, (∑ j : m, ψ_o i j * x.ofLp j) * z.ofLp i
      = ∑ i : c, ∑ j : m, ψ_o i j * x.ofLp j * z.ofLp i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ j : m, ∑ i : c, ψ_o i j * x.ofLp j * z.ofLp i := Finset.sum_comm
    _ = ∑ j : m, x.ofLp j * ∑ i : c, ψ_o i j * z.ofLp i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left-argument adjointness of `outputLin ψ_o` and `outputLin (ψ_oᵀ)`. -/
theorem inner_outputLin_left {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    [DecidableEq c] (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ c) :
    inner ℝ (outputLin ψ_o x) z = inner ℝ x (outputLin (ψ_oᵀ) z) := by
  rw [real_inner_comm, inner_outputLin_right, real_inner_comm]

/-- Nonnegativity of the regression MSE loss $G(\mathbf{x}, \mathbf{y}) =
\frac{1}{2}\|\boldsymbol{\psi}_o \mathbf{x} - \mathbf{y}\|_2^2 \ge 0$. -/
theorem regressionLoss_nonneg {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ c) :
    0 ≤ regressionLoss ψ_o x y := by
  rw [regressionLoss_def]
  positivity

/-- Global convexity of the mean-squared error `mseLoss` in its first argument on `Set.univ`. -/
theorem convexOn_mseLoss {c : Type*} [Fintype c] (y : EuclideanSpace ℝ c) :
    ConvexOn ℝ Set.univ (fun yHat : EuclideanSpace ℝ c ↦ mseLoss yHat y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [mseLoss_def, smul_eq_mul]
  have hcomb : a • u + b • v - y = a • (u - y) + b • (v - y) := by
    calc
      a • u + b • v - y = a • u + b • v - (a + b) • y := by rw [hab, one_smul]
      _ = a • (u - y) + b • (v - y) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
  have htri : ‖a • (u - y) + b • (v - y)‖ ≤ a * ‖u - y‖ + b * ‖v - y‖ := by
    calc
      ‖a • (u - y) + b • (v - y)‖ ≤ ‖a • (u - y)‖ + ‖b • (v - y)‖ := norm_add_le _ _
      _ = a * ‖u - y‖ + b * ‖v - y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • (u - y) + b • (v - y)‖ ^ 2 ≤ (a * ‖u - y‖ + b * ‖v - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (a * ‖u - y‖ + b * ‖v - y‖) ^ 2 ≤ a * ‖u - y‖ ^ 2 + b * ‖v - y‖ ^ 2 := by
    have hdiff : a * ‖u - y‖ ^ 2 + b * ‖v - y‖ ^ 2 - (a * ‖u - y‖ + b * ‖v - y‖) ^ 2 =
        a * b * (‖u - y‖ - ‖v - y‖) ^ 2 := by
      calc
        a * ‖u - y‖ ^ 2 + b * ‖v - y‖ ^ 2 - (a * ‖u - y‖ + b * ‖v - y‖) ^ 2
          = (a + b) * (a * ‖u - y‖ ^ 2 + b * ‖v - y‖ ^ 2) -
              (a * ‖u - y‖ + b * ‖v - y‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖u - y‖ - ‖v - y‖) ^ 2 := by ring
    nlinarith [hdiff, mul_nonneg ha hb, sq_nonneg (‖u - y‖ - ‖v - y‖)]
  rw [hcomb]
  nlinarith [hsq1, hsq2]

/-- Global convexity of the regression terminal loss
$x \mapsto \mathrm{regressionLoss}\;\psi_o\;x\;y$ on `Set.univ`. -/
theorem convexOn_regressionLoss {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (y : EuclideanSpace ℝ c) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ m ↦ regressionLoss ψ_o x y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simpa only [regressionLoss_def, ← mseLoss_def, map_add, map_smul] using
    (convexOn_mseLoss y).2 trivial trivial ha hb hab

/-- Smoothness of order $n$ (in particular $C^\infty$) of the regression terminal loss in its first
argument. -/
theorem contDiff_top_regressionLoss {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    {n : WithTop ℕ∞} (ψ_o : Matrix c m ℝ) (y : EuclideanSpace ℝ c) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ m ↦ regressionLoss ψ_o x y) := by
  have heq : (fun x : EuclideanSpace ℝ m ↦ regressionLoss ψ_o x y) =
      fun x ↦ (1 / 2 : ℝ) * ‖outputLin ψ_o x - y‖ ^ 2 := by
    ext x
    exact regressionLoss_def ψ_o x y
  rw [heq]
  exact contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp ((outputLin ψ_o).contDiff.sub contDiff_const))

/-- Twice continuous differentiability ($C^2$) of `regressionLoss` in its first argument. -/
theorem contDiff_regressionLoss {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (y : EuclideanSpace ℝ c) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ m ↦ regressionLoss ψ_o x y) :=
  contDiff_top_regressionLoss ψ_o y

/-- `HasGradientAt` characterization of the regression loss:
$\nabla_{\mathbf{x}} G(\mathbf{x}, \mathbf{y}) = \boldsymbol{\psi}_o^\top
(\boldsymbol{\psi}_o \mathbf{x} - \mathbf{y})$. -/
theorem hasGradientAt_regressionLoss {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    [DecidableEq c] (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ c) :
    HasGradientAt (fun z ↦ regressionLoss ψ_o z y)
      (outputLin (ψ_oᵀ) (outputLin ψ_o x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun z ↦ regressionLoss ψ_o z y) =
      fun z ↦ (1 / 2 : ℝ) * ‖outputLin ψ_o z - y‖ ^ 2 := by
    ext z
    exact regressionLoss_def ψ_o z y
  rw [heq]
  have hsub : HasFDerivAt (fun z ↦ outputLin ψ_o z - y) (outputLin ψ_o) x :=
    ((outputLin ψ_o).hasFDerivAt (x := x)).sub_const y
  refine (hsub.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  rw [inner_outputLin_right]
  ring

/-- Gradient formula for the regression terminal loss:
$\nabla_{\mathbf{x}} G(\mathbf{x}, \mathbf{y}) =
\boldsymbol{\psi}_o^\top (\boldsymbol{\psi}_o \mathbf{x} - \mathbf{y})$. -/
theorem gradient_regressionLoss {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    [DecidableEq c] (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ c) :
    gradient (fun z ↦ regressionLoss ψ_o z y) x =
      outputLin (ψ_oᵀ) (outputLin ψ_o x - y) :=
  (hasGradientAt_regressionLoss ψ_o x y).gradient

/-- Euclidean Lipschitz bound for the linear regression output layer `regressionOutput ψ_o` with
constant `outputOpNorm ψ_o`. -/
theorem norm_regressionOutput_sub_le {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x₁ x₂ : EuclideanSpace ℝ m) :
    ‖regressionOutput ψ_o x₁ - regressionOutput ψ_o x₂‖ ≤ outputOpNorm ψ_o * ‖x₁ - x₂‖ := by
  rw [regressionOutput_apply, regressionOutput_apply, ← map_sub]
  exact norm_outputLin_le ψ_o (x₁ - x₂)

/-- `LipschitzWith` formulation of `norm_regressionOutput_sub_le` with constant
`Real.toNNReal (outputOpNorm ψ_o)`. -/
theorem lipschitzWith_regressionOutput {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) :
    LipschitzWith (Real.toNNReal (outputOpNorm ψ_o)) (regressionOutput ψ_o) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (outputOpNorm_nonneg ψ_o), dist_eq_norm, dist_eq_norm]
  exact norm_regressionOutput_sub_le ψ_o x₁ x₂

/-- First-argument Lipschitz bound for the spatial gradient of `regressionLoss` with constant
$\|\boldsymbol{\psi}_o\|_2^2$. -/
theorem norm_gradient_regressionLoss_sub_fst_le {m c : Type*} [Fintype m] [DecidableEq m]
    [Fintype c] (ψ_o : Matrix c m ℝ) (x₁ x₂ : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ c) :
    ‖gradient (fun z ↦ regressionLoss ψ_o z y) x₁ -
        gradient (fun z ↦ regressionLoss ψ_o z y) x₂‖ ≤
      outputOpNorm ψ_o ^ 2 * ‖x₁ - x₂‖ := by
  classical
  rw [gradient_regressionLoss, gradient_regressionLoss, ← map_sub]
  have hsub : (outputLin ψ_o x₁ - y) - (outputLin ψ_o x₂ - y) = outputLin ψ_o (x₁ - x₂) := by
    rw [sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub]
  calc
    ‖outputLin (ψ_oᵀ) (outputLin ψ_o (x₁ - x₂))‖
      ≤ outputOpNorm (ψ_oᵀ) * ‖outputLin ψ_o (x₁ - x₂)‖ := norm_outputLin_le _ _
    _ = outputOpNorm ψ_o * ‖outputLin ψ_o (x₁ - x₂)‖ := by rw [outputOpNorm_transpose]
    _ ≤ outputOpNorm ψ_o * (outputOpNorm ψ_o * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (norm_outputLin_le ψ_o (x₁ - x₂)) (outputOpNorm_nonneg ψ_o)
    _ = outputOpNorm ψ_o ^ 2 * ‖x₁ - x₂‖ := by ring

/-- Second-argument Lipschitz bound for the spatial gradient of `regressionLoss` with constant
$\|\boldsymbol{\psi}_o\|_2$. -/
theorem norm_gradient_regressionLoss_sub_snd_le {m c : Type*} [Fintype m] [DecidableEq m]
    [Fintype c] (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m)
    (y₁ y₂ : EuclideanSpace ℝ c) :
    ‖gradient (fun z ↦ regressionLoss ψ_o z y₁) x -
        gradient (fun z ↦ regressionLoss ψ_o z y₂) x‖ ≤
      outputOpNorm ψ_o * ‖y₁ - y₂‖ := by
  classical
  rw [gradient_regressionLoss, gradient_regressionLoss, ← map_sub]
  have hsub : (outputLin ψ_o x - y₁) - (outputLin ψ_o x - y₂) = -(y₁ - y₂) := by abel
  rw [hsub, map_neg, norm_neg]
  calc
    ‖outputLin (ψ_oᵀ) (y₁ - y₂)‖ ≤ outputOpNorm (ψ_oᵀ) * ‖y₁ - y₂‖ := norm_outputLin_le _ _
    _ = outputOpNorm ψ_o * ‖y₁ - y₂‖ := by rw [outputOpNorm_transpose]

/-- `LipschitzWith` formulation of `norm_gradient_regressionLoss_sub_fst_le`. -/
theorem lipschitzWith_gradient_regressionLoss_fst {m c : Type*} [Fintype m] [DecidableEq m]
    [Fintype c] (ψ_o : Matrix c m ℝ) (y : EuclideanSpace ℝ c) :
    LipschitzWith (Real.toNNReal (outputOpNorm ψ_o ^ 2))
      (fun x ↦ gradient (fun z ↦ regressionLoss ψ_o z y) x) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _), dist_eq_norm, dist_eq_norm]
  exact norm_gradient_regressionLoss_sub_fst_le ψ_o x₁ x₂ y

/-- `LipschitzWith` formulation of `norm_gradient_regressionLoss_sub_snd_le`. -/
theorem lipschitzWith_gradient_regressionLoss_snd {m c : Type*} [Fintype m] [DecidableEq m]
    [Fintype c] (ψ_o : Matrix c m ℝ) (x : EuclideanSpace ℝ m) :
    LipschitzWith (Real.toNNReal (outputOpNorm ψ_o))
      (fun y ↦ gradient (fun z ↦ regressionLoss ψ_o z y) x) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal _ (outputOpNorm_nonneg ψ_o), dist_eq_norm, dist_eq_norm]
  exact norm_gradient_regressionLoss_sub_snd_le ψ_o x y₁ y₂

/-- Joint Lipschitz continuity of the spatial gradient
$\nabla_{\mathbf{x}} G(\mathbf{x}, \mathbf{y})$ for the regression loss in its first and second
arguments with Lipschitz constants $L^2 = \|\boldsymbol{\psi}_o\|_2^2$ and
$L = \|\boldsymbol{\psi}_o\|_2$, respectively. -/
theorem lemma_lipschitz_regression {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c]
    (ψ_o : Matrix c m ℝ) (x x₁ x₂ : EuclideanSpace ℝ m)
    (y y₁ y₂ : EuclideanSpace ℝ c) :
    ‖gradient (fun z ↦ regressionLoss ψ_o z y) x₁ -
        gradient (fun z ↦ regressionLoss ψ_o z y) x₂‖ ≤
      outputOpNorm ψ_o ^ 2 * ‖x₁ - x₂‖ ∧
    ‖gradient (fun z ↦ regressionLoss ψ_o z y₁) x -
        gradient (fun z ↦ regressionLoss ψ_o z y₂) x‖ ≤
      outputOpNorm ψ_o * ‖y₁ - y₂‖ :=
  ⟨norm_gradient_regressionLoss_sub_fst_le ψ_o x₁ x₂ y,
    norm_gradient_regressionLoss_sub_snd_le ψ_o x y₁ y₂⟩

/-! ### 3. Classification Loss Decomposition, Regularity, Gradient, and Lipschitz Bounds -/

private lemma univ_nonempty_of_isProbSimplexVec {c : ℕ} {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) :
    (Finset.univ : Finset (Fin c)).Nonempty := by
  rw [isProbSimplexVec_def] at hy
  exact hy.nonempty

/-- Decomposition of the softmax cross-entropy loss on the probability simplex $\Delta^{c-1}$ into
a linear term plus log-sum-exp:
$G(\mathbf{x}, \mathbf{y}) = -\langle \mathbf{y}, \boldsymbol{\psi}_o \mathbf{x} \rangle +
\mathrm{logSumExp}(\boldsymbol{\psi}_o \mathbf{x})$. -/
theorem classificationLoss_eq_neg_inner_add_logSumExp {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℕ} (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) :
    classificationLoss ψ_o x y =
      -inner ℝ y (outputLin ψ_o x) + logSumExpVec (outputLin ψ_o x) := by
  have hs : (Finset.univ : Finset (Fin c)).Nonempty := univ_nonempty_of_isProbSimplexVec hy
  have hysum : ∑ i : Fin c, y.ofLp i = 1 := (isProbSimplexVec_iff.mp hy).2
  rw [classificationLoss_def, crossEntropyLoss_def, logSumExpVec_def]
  have hlog (i : Fin c) :
      Real.log ((softmaxVec (outputLin ψ_o x)).ofLp i) =
        (outputLin ψ_o x).ofLp i -
          (Finset.univ : Finset (Fin c)).logSumExp (outputLin ψ_o x).ofLp := by
    rw [ofLp_softmaxVec_apply, Finset.log_softmax hs (outputLin ψ_o x).ofLp i]
  simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hysum, one_mul]
  have hinner : inner ℝ y (outputLin ψ_o x) =
      ∑ i : Fin c, y.ofLp i * (outputLin ψ_o x).ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hinner]
  ring

/-- Nonnegativity of `classificationLoss` for every probability-simplex target `y ∈ Δ^{c-1}`. -/
theorem classificationLoss_nonneg {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) :
    0 ≤ classificationLoss ψ_o x y := by
  have hy0 : ∀ i : Fin c, 0 ≤ y.ofLp i := (isProbSimplexVec_iff.mp hy).1
  rw [classificationLoss_def, crossEntropyLoss_def, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy0 i) ?_
  rw [ofLp_softmaxVec_apply]
  exact Real.log_nonpos (Finset.softmax_nonneg _ _ i)
    (Finset.softmax_le_one _ (Finset.mem_univ i))

/-- Global convexity of `classificationLoss` in its first argument on `Set.univ` for every
probability-simplex target `y ∈ Δ^{c-1}`. -/
theorem convexOn_classificationLoss {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) {y : EuclideanSpace ℝ (Fin c)} (hy : IsProbSimplexVec y) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ m ↦ classificationLoss ψ_o x y) := by
  have heq : (fun x : EuclideanSpace ℝ m ↦ classificationLoss ψ_o x y) =
      fun x ↦ -inner ℝ y (outputLin ψ_o x) + logSumExpVec (outputLin ψ_o x) :=
    funext fun x ↦ classificationLoss_eq_neg_inner_add_logSumExp ψ_o x hy
  rw [heq]
  have hlin : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ m ↦ -inner ℝ y (outputLin ψ_o x)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [map_add, map_smul, inner_add_right, inner_smul_right, smul_eq_mul]
    linarith
  have hlse : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ m ↦ logSumExpVec (outputLin ψ_o x)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simpa only [map_add, map_smul] using convexOn_logSumExpVec.2 trivial trivial ha hb hab
  exact hlin.add hlse

/-- Smoothness of order $n$ (in particular $C^\infty$) of `classificationLoss` in its first
argument. -/
theorem contDiff_top_classificationLoss {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    {n : WithTop ℕ∞} (ψ_o : Matrix (Fin c) m ℝ) (y : EuclideanSpace ℝ (Fin c)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ m ↦ classificationLoss ψ_o x y) := by
  have heq : (fun x : EuclideanSpace ℝ m ↦ classificationLoss ψ_o x y) =
      fun x ↦ -∑ i : Fin c, y.ofLp i * Real.log ((softmaxVec (outputLin ψ_o x)).ofLp i) := by
    ext x
    rw [classificationLoss_def, crossEntropyLoss_def]
  rw [heq]
  refine ContDiff.neg (ContDiff.sum fun i _ ↦ ?_)
  have hs : (Finset.univ : Finset (Fin c)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hcoord : ContDiff ℝ n
      (fun x : EuclideanSpace ℝ m ↦ (softmaxVec (outputLin ψ_o x)).ofLp i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_softmaxVec).comp
      (outputLin ψ_o).contDiff
  refine contDiff_const.mul (hcoord.log fun x ↦ ?_)
  rw [ofLp_softmaxVec_apply]
  exact (Finset.softmax_pos hs (outputLin ψ_o x).ofLp i).ne'

/-- Twice continuous differentiability ($C^2$) of `classificationLoss` in its first argument. -/
theorem contDiff_classificationLoss {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (y : EuclideanSpace ℝ (Fin c)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ m ↦ classificationLoss ψ_o x y) :=
  contDiff_top_classificationLoss ψ_o y

/-- `HasGradientAt` characterization of `classificationLoss` for a probability-simplex target
`y ∈ Δ^{c-1}`: $\nabla_{\mathbf{x}} G(\mathbf{x}, \mathbf{y}) = -\boldsymbol{\psi}_o^\top \mathbf{y}
+ \boldsymbol{\psi}_o^\top \mathrm{Softmax}(\boldsymbol{\psi}_o \mathbf{x})$. -/
theorem hasGradientAt_classificationLoss {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) :
    HasGradientAt (fun z ↦ classificationLoss ψ_o z y)
      (-outputLin (ψ_oᵀ) y + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun z ↦ classificationLoss ψ_o z y) =
      fun z ↦ -inner ℝ y (outputLin ψ_o z) + logSumExpVec (outputLin ψ_o z) :=
    funext fun z ↦ classificationLoss_eq_neg_inner_add_logSumExp ψ_o z hy
  rw [heq]
  have hlin_eq : (fun z : EuclideanSpace ℝ m ↦ -inner ℝ y (outputLin ψ_o z)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (-outputLin (ψ_oᵀ) y) := by
    ext z
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_outputLin_right]
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ m ↦ -inner ℝ y (outputLin ψ_o z))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (-outputLin (ψ_oᵀ) y)) x := by
    rw [hlin_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (-outputLin (ψ_oᵀ) y)).hasFDerivAt
  have hlse : HasFDerivAt (fun z : EuclideanSpace ℝ m ↦ logSumExpVec (outputLin ψ_o z))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c))
        (softmaxVec (outputLin ψ_o x))).comp (outputLin ψ_o)) x :=
    (hasFDerivAt_logSumExpVec (outputLin ψ_o x)).comp x (outputLin ψ_o).hasFDerivAt
  refine (hlin.add hlse).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, inner_outputLin_right]

/-- Spatial gradient formula for `classificationLoss` when `y ∈ Δ^{c-1}`:
$\nabla_{\mathbf{x}} G(\mathbf{x}, \mathbf{y}) = -\boldsymbol{\psi}_o^\top \mathbf{y} +
\boldsymbol{\psi}_o^\top \mathrm{Softmax}(\boldsymbol{\psi}_o \mathbf{x})$. -/
theorem gradient_classificationLoss {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) :
    gradient (fun z ↦ classificationLoss ψ_o z y) x =
      -outputLin (ψ_oᵀ) y + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x)) :=
  (hasGradientAt_classificationLoss ψ_o x hy).gradient

/-- Euclidean Lipschitz bound for the softmax classification output layer `classificationOutput ψ_o`
with constant `outputOpNorm ψ_o`. -/
theorem norm_classificationOutput_sub_le {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x₁ x₂ : EuclideanSpace ℝ m) :
    ‖classificationOutput ψ_o x₁ - classificationOutput ψ_o x₂‖ ≤ outputOpNorm ψ_o * ‖x₁ - x₂‖ := by
  rw [classificationOutput_apply, classificationOutput_apply]
  calc
    ‖softmaxVec (outputLin ψ_o x₁) - softmaxVec (outputLin ψ_o x₂)‖
      ≤ ‖outputLin ψ_o x₁ - outputLin ψ_o x₂‖ := norm_softmaxVec_sub_le _ _
    _ = ‖outputLin ψ_o (x₁ - x₂)‖ := by rw [← map_sub]
    _ ≤ outputOpNorm ψ_o * ‖x₁ - x₂‖ := norm_outputLin_le ψ_o (x₁ - x₂)

/-- `LipschitzWith` formulation of `norm_classificationOutput_sub_le` with constant
`Real.toNNReal (outputOpNorm ψ_o)`. -/
theorem lipschitzWith_classificationOutput {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) :
    LipschitzWith (Real.toNNReal (outputOpNorm ψ_o)) (classificationOutput ψ_o) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (outputOpNorm_nonneg ψ_o), dist_eq_norm, dist_eq_norm]
  exact norm_classificationOutput_sub_le ψ_o x₁ x₂

/-- First-argument Lipschitz bound for the spatial gradient of `classificationLoss` with constant
$\|\boldsymbol{\psi}_o\|_2^2$ when `y ∈ Δ^{c-1}`. -/
theorem norm_gradient_classificationLoss_sub_fst_le {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℕ} (ψ_o : Matrix (Fin c) m ℝ) (x₁ x₂ : EuclideanSpace ℝ m)
    {y : EuclideanSpace ℝ (Fin c)} (hy : IsProbSimplexVec y) :
    ‖gradient (fun z ↦ classificationLoss ψ_o z y) x₁ -
        gradient (fun z ↦ classificationLoss ψ_o z y) x₂‖ ≤
      outputOpNorm ψ_o ^ 2 * ‖x₁ - x₂‖ := by
  rw [gradient_classificationLoss ψ_o x₁ hy, gradient_classificationLoss ψ_o x₂ hy]
  have hcancel :
      (-outputLin (ψ_oᵀ) y + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x₁))) -
        (-outputLin (ψ_oᵀ) y + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x₂))) =
      outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x₁) - softmaxVec (outputLin ψ_o x₂)) := by
    rw [add_sub_add_left_eq_sub, ← map_sub]
  rw [hcancel]
  calc
    ‖outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x₁) - softmaxVec (outputLin ψ_o x₂))‖
      ≤ outputOpNorm (ψ_oᵀ) *
          ‖softmaxVec (outputLin ψ_o x₁) - softmaxVec (outputLin ψ_o x₂)‖ :=
          norm_outputLin_le _ _
    _ ≤ outputOpNorm (ψ_oᵀ) * ‖outputLin ψ_o x₁ - outputLin ψ_o x₂‖ :=
          mul_le_mul_of_nonneg_left (norm_softmaxVec_sub_le _ _) (outputOpNorm_nonneg _)
    _ = outputOpNorm ψ_o * ‖outputLin ψ_o (x₁ - x₂)‖ := by
          rw [outputOpNorm_transpose, ← map_sub]
    _ ≤ outputOpNorm ψ_o * (outputOpNorm ψ_o * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (norm_outputLin_le ψ_o (x₁ - x₂)) (outputOpNorm_nonneg ψ_o)
    _ = outputOpNorm ψ_o ^ 2 * ‖x₁ - x₂‖ := by ring

/-- Second-argument Lipschitz bound for the spatial gradient of `classificationLoss` on the
probability simplex $\Delta^{c-1}$ with constant $\|\boldsymbol{\psi}_o\|_2$. -/
theorem norm_gradient_classificationLoss_sub_snd_le {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℕ} (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m)
    {y₁ y₂ : EuclideanSpace ℝ (Fin c)} (hy₁ : IsProbSimplexVec y₁) (hy₂ : IsProbSimplexVec y₂) :
    ‖gradient (fun z ↦ classificationLoss ψ_o z y₁) x -
        gradient (fun z ↦ classificationLoss ψ_o z y₂) x‖ ≤
      outputOpNorm ψ_o * ‖y₁ - y₂‖ := by
  rw [gradient_classificationLoss ψ_o x hy₁, gradient_classificationLoss ψ_o x hy₂]
  have hcancel :
      (-outputLin (ψ_oᵀ) y₁ + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x))) -
        (-outputLin (ψ_oᵀ) y₂ + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x))) =
      -outputLin (ψ_oᵀ) (y₁ - y₂) := by
    calc
      (-outputLin (ψ_oᵀ) y₁ + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x))) -
          (-outputLin (ψ_oᵀ) y₂ + outputLin (ψ_oᵀ) (softmaxVec (outputLin ψ_o x)))
        = outputLin (ψ_oᵀ) y₂ - outputLin (ψ_oᵀ) y₁ := by abel
      _ = -(outputLin (ψ_oᵀ) y₁ - outputLin (ψ_oᵀ) y₂) := (neg_sub _ _).symm
      _ = -outputLin (ψ_oᵀ) (y₁ - y₂) := by rw [← map_sub]
  rw [hcancel, norm_neg]
  calc
    ‖outputLin (ψ_oᵀ) (y₁ - y₂)‖ ≤ outputOpNorm (ψ_oᵀ) * ‖y₁ - y₂‖ := norm_outputLin_le _ _
    _ = outputOpNorm ψ_o * ‖y₁ - y₂‖ := by rw [outputOpNorm_transpose]

/-- `LipschitzWith` formulation of `norm_gradient_classificationLoss_sub_fst_le`. -/
theorem lipschitzWith_gradient_classificationLoss_fst {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℕ} (ψ_o : Matrix (Fin c) m ℝ) {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) :
    LipschitzWith (Real.toNNReal (outputOpNorm ψ_o ^ 2))
      (fun x ↦ gradient (fun z ↦ classificationLoss ψ_o z y) x) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _), dist_eq_norm, dist_eq_norm]
  exact norm_gradient_classificationLoss_sub_fst_le ψ_o x₁ x₂ hy

/-- `LipschitzOnWith` formulation of `norm_gradient_classificationLoss_sub_snd_le` over the
probability simplex `{y | IsProbSimplexVec y}`. -/
theorem lipschitzOnWith_gradient_classificationLoss_snd {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℕ} (ψ_o : Matrix (Fin c) m ℝ) (x : EuclideanSpace ℝ m) :
    LipschitzOnWith (Real.toNNReal (outputOpNorm ψ_o))
      (fun y ↦ gradient (fun z ↦ classificationLoss ψ_o z y) x)
      {y | IsProbSimplexVec y} := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [Real.coe_toNNReal _ (outputOpNorm_nonneg ψ_o), dist_eq_norm, dist_eq_norm]
  exact norm_gradient_classificationLoss_sub_snd_le ψ_o x hy₁ hy₂

/-- Joint Lipschitz continuity of the spatial gradient
$\nabla_{\mathbf{x}} G(\mathbf{x}, \mathbf{y})$ for the classification / next-token prediction loss
in its first and second arguments on the probability simplex $\Delta^{c-1}$ with Lipschitz
constants $L^2 = \|\boldsymbol{\psi}_o\|_2^2$ and $L = \|\boldsymbol{\psi}_o\|_2$, respectively. -/
theorem lemma_lipschitz_classification {m : Type*} [Fintype m] [DecidableEq m] {c : ℕ}
    (ψ_o : Matrix (Fin c) m ℝ) (x x₁ x₂ : EuclideanSpace ℝ m)
    {y y₁ y₂ : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) (hy₁ : IsProbSimplexVec y₁) (hy₂ : IsProbSimplexVec y₂) :
    ‖gradient (fun z ↦ classificationLoss ψ_o z y) x₁ -
        gradient (fun z ↦ classificationLoss ψ_o z y) x₂‖ ≤
      outputOpNorm ψ_o ^ 2 * ‖x₁ - x₂‖ ∧
    ‖gradient (fun z ↦ classificationLoss ψ_o z y₁) x -
        gradient (fun z ↦ classificationLoss ψ_o z y₂) x‖ ≤
      outputOpNorm ψ_o * ‖y₁ - y₂‖ :=
  ⟨norm_gradient_classificationLoss_sub_fst_le ψ_o x₁ x₂ hy,
    norm_gradient_classificationLoss_sub_snd_le ψ_o x hy₁ hy₂⟩

end Papers.arxiv_2505_13499

end
