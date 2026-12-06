module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxin Xiong, Xi Gao, Linxin Yang, Jiang
   Xue, Xiaodong Luo, Akang Wang, "Solving Quadratic Programs via Deep Unrolled Douglas-Rachford
   Splitting", arXiv:2508.11869v1, https://arxiv.org/abs/2508.11869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11869.Algorithms
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Wolfe Line-Search Contraction and Resolvent-Error Bounds

Formalization of the Wolfe line-search contraction analysis and resolvent-error convolution
bound from Appendix A (`main.tex:908-1018`) of Xiong et al., *Solving Quadratic Programs via
Deep Unrolled Douglas-Rachford Splitting* (`arXiv:2508.11869v1`):

1. **Wolfe line-search conditions (`eq:line_search1`, `eq:line_search2`)**:
   `SatisfiesWolfeConditions` and its equivalence (`satisfiesWeakWolfe_leastSquares_iff`) with
   `Optimization.SatisfiesWeakWolfe` on the 1D steepest-descent ray.
2. **Gradient Lipschitz & Rayleigh-quotient bounds (`main.tex:939-975`)**: quadratic gradient
   Lipschitz constant $L_{\mathrm{op}}^2$ via `idAddKktLinOpNormBound P A`, step-size lower
   bound $(1 - c_2) / L_{\mathrm{op}}^2$, singular-value bound
   $\|\nabla f_w(\tilde{u})\|^2 \ge 2 f_w(\tilde{u})$ for $P \succeq 0$, and geometric residual
   contraction $\rho = \sqrt{1 - 2 c_1 (1 - c_2) / L_{\mathrm{op}}^2} \in [0, 1)$.
3. **Inexact DR form & conditional resolvent-error summability (`main.tex:908-918, 995-1018`)**:
   resolvent residual $\epsilon^k = \tilde{u}^{k+1} - (I + M)^{-1}(w^k - q)$, rewriting
   Algorithm 2 in Corollary 5's inexact DR form, and proving $\sum_k \|\epsilon^k\| < \infty$
   under residual contraction and summable shadow increments $\sum_k \|w^{k+1} - w^k\| < \infty$.

## Main declarations

- `SatisfiesWolfeConditions`, `satisfiesWolfeConditions_def`, `satisfiesWolfeConditions_iff`,
  `satisfiesWeakWolfe_leastSquares_iff`, `norm_leastSquaresGrad_sub_le`,
  `wolfe_stepSize_lower_bound`, `rayleigh_grad_norm_sq_ge`,
  `wolfe_leastSquares_residual_contraction`, `drgdResolventErrorFrom`, `drgdResolventError`,
  `drgdSeqFrom_w_succ_eq_inexactDR`, `drgdSeq_w_succ_eq_inexactDR`,
  `summable_resolvent_errorFrom_of_summable_diff`, `summable_resolvent_error_of_summable_diff`
  (in `Papers.arxiv_2508_11869`).

## Source correspondence

- `main.tex`, Appendix A (`eq:line_search1`, lines 908–1018).

## Formalization Notes

- In `main.tex:939, 973, 985`, squares are omitted on $\sigma_{\max}(I+M)$ and
  $\sigma_{\min}(I+M)$, and `main.tex:991` writes $\tau$ instead of $\sqrt{\tau}$. Accordingly,
  `norm_leastSquaresGrad_sub_le`, `rayleigh_grad_norm_sq_ge`, and
  `wolfe_leastSquares_residual_contraction` use $L_{\mathrm{op}}^2$, $\sigma_{\min}^2 \ge 1$,
  and $\rho = \sqrt{1 - 2 c_1 (1 - c_2) / L_{\mathrm{op}}^2}$.
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

section WolfeAndErrors

/-- The weak Wolfe line-search conditions (`eq:line_search1` and `eq:line_search2`,
`main.tex:925-933`) at iterate $\tilde{u}$ with step size $\eta > 0$ and parameters
$0 < c_1 < c_2 < 1$. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesWolfeConditions {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (c₁ c₂ η : ℝ) : Prop :=
  let uTildeNext := uTilde - η • leastSquaresGrad P A c b w uTilde
  leastSquaresObj P A c b w uTilde - leastSquaresObj P A c b w uTildeNext ≥
      c₁ * η * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 ∧
    ⟪leastSquaresGrad P A c b w uTildeNext, leastSquaresGrad P A c b w uTilde⟫_ℝ ≤
      c₂ * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2

/-- Definitional unfolding of `SatisfiesWolfeConditions`. -/
theorem satisfiesWolfeConditions_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (c₁ c₂ η : ℝ) :
    SatisfiesWolfeConditions P A c b w uTilde c₁ c₂ η =
      (let uTildeNext := uTilde - η • leastSquaresGrad P A c b w uTilde
      leastSquaresObj P A c b w uTilde - leastSquaresObj P A c b w uTildeNext ≥
          c₁ * η * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 ∧
        ⟪leastSquaresGrad P A c b w uTildeNext, leastSquaresGrad P A c b w uTilde⟫_ℝ ≤
          c₂ * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2) := rfl

/-- Expanded characterization of `SatisfiesWolfeConditions`. -/
theorem satisfiesWolfeConditions_iff {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (c₁ c₂ η : ℝ) :
    SatisfiesWolfeConditions P A c b w uTilde c₁ c₂ η ↔
      leastSquaresObj P A c b w uTilde -
          leastSquaresObj P A c b w (uTilde - η • leastSquaresGrad P A c b w uTilde) ≥
        c₁ * η * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 ∧
      ⟪leastSquaresGrad P A c b w (uTilde - η • leastSquaresGrad P A c b w uTilde),
          leastSquaresGrad P A c b w uTilde⟫_ℝ ≤
        c₂ * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 := Iff.rfl

/-- Exact equivalence between `SatisfiesWolfeConditions` along the steepest-descent ray and
canonical `Optimization.SatisfiesWeakWolfe` on the 1D line-search slice
$t \mapsto f_w(\tilde{u} - t \nabla f_w(\tilde{u}))$. -/
theorem satisfiesWeakWolfe_leastSquares_iff {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    {c₁ c₂ η : ℝ} (hη : 0 < η) :
    SatisfiesWolfeConditions P A c b w uTilde c₁ c₂ η ↔
      Optimization.SatisfiesWeakWolfe
        (fun t : ℝ ↦ leastSquaresObj P A c b w
          (uTilde - t • leastSquaresGrad P A c b w uTilde)) c₁ c₂ η := by
  let g := leastSquaresGrad P A c b w uTilde
  let φ : ℝ → ℝ := fun t ↦ leastSquaresObj P A c b w (uTilde - t • g)
  have hderiv :
      ∀ t : ℝ, HasDerivAt φ (-⟪leastSquaresGrad P A c b w (uTilde - t • g), g⟫_ℝ) t := by
    intro t
    have hline := (hasDerivAt_const t uTilde).sub ((hasDerivAt_id t).smul_const g)
    have hcomp :=
      (hasFDerivAt_leastSquaresObj P A c b w (uTilde - t • g)).comp_hasDerivAt t hline
    change HasDerivAt φ _ t
    exact hcomp.congr_deriv (by simp [innerSL_apply_apply, inner_neg_right])
  have h0 : HasDerivAt φ (-‖g‖ ^ 2) 0 := by
    simpa [g, real_inner_self_eq_norm_sq] using hderiv 0
  rw [Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt h0 (hderiv η),
    satisfiesWolfeConditions_iff]
  have hφ0 : φ 0 = leastSquaresObj P A c b w uTilde := by simp [φ]
  have hφη : φ η = leastSquaresObj P A c b w (uTilde - η • g) := rfl
  rw [hφ0, hφη]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hη, by linarith, by linarith⟩,
    fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Gradient Lipschitz bound for $f_w$:
$\|\nabla f_w(\tilde{u}_1) - \nabla f_w(\tilde{u}_2)\| \le
L_{\mathrm{op}}^2 \|\tilde{u}_1 - \tilde{u}_2\|$ (`main.tex:939`). -/
theorem norm_leastSquaresGrad_sub_le {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w u₁ u₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖leastSquaresGrad P A c b w u₁ - leastSquaresGrad P A c b w u₂‖ ≤
      idAddKktLinOpNormBound P A ^ 2 * ‖u₁ - u₂‖ := by
  simp only [leastSquaresGrad_apply, ← map_sub, sub_sub_sub_cancel_right]
  calc ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) (idAddKktLinOp P A (u₁ - u₂))‖
      ≤ idAddKktLinOpNormBound P A * ‖idAddKktLinOp P A (u₁ - u₂)‖ :=
        norm_transposeIdAdd_le P A _
    _ ≤ idAddKktLinOpNormBound P A * (idAddKktLinOpNormBound P A * ‖u₁ - u₂‖) :=
        mul_le_mul_of_nonneg_left (norm_idAddKktLinOp_le P A (u₁ - u₂))
          (pos_idAddKktLinOpNormBound P A).le
    _ = idAddKktLinOpNormBound P A ^ 2 * ‖u₁ - u₂‖ := by ring

/-- Step-size lower bound from the curvature condition (`eq:line_search2`, `main.tex:950-953`):
when $\nabla f_w(\tilde{u}) \ne 0$, $\eta \ge \frac{1 - c_2}{L_{\mathrm{op}}^2}$. -/
theorem wolfe_stepSize_lower_bound {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    {c₁ c₂ η : ℝ} (hη : 0 < η)
    (hwolfe : SatisfiesWolfeConditions P A c b w uTilde c₁ c₂ η)
    (hgrad_ne : leastSquaresGrad P A c b w uTilde ≠ 0) :
    (1 - c₂) / idAddKktLinOpNormBound P A ^ 2 ≤ η := by
  set g := leastSquaresGrad P A c b w uTilde
  set uNext := uTilde - η • g
  set gNext := leastSquaresGrad P A c b w uNext
  have hcurv : ⟪gNext, g⟫_ℝ ≤ c₂ * ‖g‖ ^ 2 := hwolfe.2
  have hsub_inner : (1 - c₂) * ‖g‖ ^ 2 ≤ -⟪gNext - g, g⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hlip : ‖gNext - g‖ ≤ η * idAddKktLinOpNormBound P A ^ 2 * ‖g‖ := by
    have h1 := norm_leastSquaresGrad_sub_le P A c b w uNext uTilde
    have hdiff : uNext - uTilde = -(η • g) := by dsimp only [uNext]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le] at h1
    linarith [show idAddKktLinOpNormBound P A ^ 2 * (η * ‖g‖) =
      η * idAddKktLinOpNormBound P A ^ 2 * ‖g‖ by ring]
  have hcs : -⟪gNext - g, g⟫_ℝ ≤ η * idAddKktLinOpNormBound P A ^ 2 * ‖g‖ ^ 2 := by
    calc -⟪gNext - g, g⟫_ℝ
        ≤ |⟪gNext - g, g⟫_ℝ| := neg_le_abs _
      _ ≤ ‖gNext - g‖ * ‖g‖ := abs_real_inner_le_norm _ _
      _ ≤ (η * idAddKktLinOpNormBound P A ^ 2 * ‖g‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg g)
      _ = η * idAddKktLinOpNormBound P A ^ 2 * ‖g‖ ^ 2 := by ring
  have hg_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
  have h1c2 : 1 - c₂ ≤ η * idAddKktLinOpNormBound P A ^ 2 :=
    le_of_mul_le_mul_right (hsub_inner.trans hcs) hg_sq_pos
  have hLpos : 0 < idAddKktLinOpNormBound P A ^ 2 :=
    sq_pos_of_pos (pos_idAddKktLinOpNormBound P A)
  exact (div_le_iff₀ hLpos).mpr h1c2

private lemma inner_transposeIdAdd_self_ge_aux {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖v‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v, v⟫_ℝ := by
  rw [inner_transposeIdAdd_left, idAddKktLinOp_apply, inner_add_right, real_inner_self_eq_norm_sq]
  linarith [inner_kktLinOp_nonneg hP A v]

/-- Rayleigh-quotient / singular-value bound (`main.tex:969-975`):
$\|\nabla f_w(\tilde{u})\|^2 \ge 2 f_w(\tilde{u}) = \|(I + M)\tilde{u} - (w - q)\|^2$
when $P \succeq 0$. -/
theorem rayleigh_grad_norm_sq_ge {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    2 * leastSquaresObj P A c b w uTilde ≤ ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 := by
  set r := idAddKktLinOp P A uTilde - (w - kktVec c b)
  have hr_le : ‖r‖ ≤ ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) r‖ := by
    rcases eq_or_ne r 0 with hz | hnz
    · rw [hz, norm_zero]; exact norm_nonneg _
    · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hnz
      have hsq : ‖r‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) r‖ * ‖r‖ :=
        (inner_transposeIdAdd_self_ge_aux hP A r).trans (real_inner_le_norm _ _)
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hr_pos
  have hsq2 : ‖r‖ ^ 2 ≤ ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 := by
    rw [leastSquaresGrad_apply]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  rw [leastSquaresObj_apply]
  linarith

/-- Residual contraction under Wolfe line search (`main.tex:983-992`):
with $\rho = \sqrt{1 - \frac{2 c_1 (1 - c_2)}{L_{\mathrm{op}}^2}} \in [0, 1)$,
$\|(I + M)\tilde{u}^{k+1} - (w^k - q)\| \le \rho \|(I + M)\tilde{u}^k - (w^k - q)\|$. -/
theorem wolfe_leastSquares_residual_contraction {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    {c₁ c₂ η : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hη : 0 < η) (hwolfe : SatisfiesWolfeConditions P A c b w uTilde c₁ c₂ η) :
    let uTildeNext := uTilde - η • leastSquaresGrad P A c b w uTilde
    let rho := Real.sqrt (1 - 2 * c₁ * (1 - c₂) / idAddKktLinOpNormBound P A ^ 2)
    0 ≤ rho ∧ rho < 1 ∧
      ‖idAddKktLinOp P A uTildeNext - (w - kktVec c b)‖ ≤
        rho * ‖idAddKktLinOp P A uTilde - (w - kktVec c b)‖ := by
  set L2 := idAddKktLinOpNormBound P A ^ 2
  have hL2_ge : 1 ≤ L2 := by have h1 := one_le_idAddKktLinOpNormBound P A; nlinarith
  have hL2_pos : 0 < L2 := lt_of_lt_of_le zero_lt_one hL2_ge
  have hnum_pos : 0 < 2 * c₁ * (1 - c₂) := by nlinarith
  have hnum_lt : 2 * c₁ * (1 - c₂) < L2 := by
    have h4 : 4 * c₁ * (1 - c₂) < 4 * c₂ * (1 - c₂) := by nlinarith
    nlinarith [sq_nonneg (2 * c₂ - 1)]
  have hfrac_pos : 0 < 2 * c₁ * (1 - c₂) / L2 := div_pos hnum_pos hL2_pos
  have hfrac_lt : 2 * c₁ * (1 - c₂) / L2 < 1 := (div_lt_one hL2_pos).mpr hnum_lt
  set rho := Real.sqrt (1 - 2 * c₁ * (1 - c₂) / L2)
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sqrt_lt' zero_lt_one]; linarith
  · set uTildeNext := uTilde - η • leastSquaresGrad P A c b w uTilde
    have hobj_le : leastSquaresObj P A c b w uTildeNext ≤
        (1 - 2 * c₁ * (1 - c₂) / L2) * leastSquaresObj P A c b w uTilde := by
      rcases eq_or_ne (leastSquaresGrad P A c b w uTilde) 0 with hgz | hgnz
      · rw [show uTildeNext = uTilde by simp [uTildeNext, hgz]]
        have hobj_nn : 0 ≤ leastSquaresObj P A c b w uTilde := by
          rw [leastSquaresObj_apply]; positivity
        have h2f : 2 * leastSquaresObj P A c b w uTilde ≤ 0 := by
          have hr := rayleigh_grad_norm_sq_ge hP A c b w uTilde
          rw [hgz, norm_zero] at hr; linarith
        rw [le_antisymm (by linarith) hobj_nn, mul_zero]
      · have hη_lb := wolfe_stepSize_lower_bound P A c b w uTilde hη hwolfe hgnz
        have harm : c₁ * η * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 ≤
            leastSquaresObj P A c b w uTilde - leastSquaresObj P A c b w uTildeNext := hwolfe.1
        have hray := rayleigh_grad_norm_sq_ge hP A c b w uTilde
        have h1 : c₁ * ((1 - c₂) / L2) * (2 * leastSquaresObj P A c b w uTilde) ≤
            c₁ * η * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hη_lb hc₁.le) hray
            (by rw [leastSquaresObj_apply]; positivity) (mul_nonneg hc₁.le hη.le)
        have hlin : (1 - 2 * c₁ * (1 - c₂) / L2) * leastSquaresObj P A c b w uTilde =
            leastSquaresObj P A c b w uTilde -
              c₁ * ((1 - c₂) / L2) * (2 * leastSquaresObj P A c b w uTilde) := by ring
        linarith
    have hsq_le : ‖idAddKktLinOp P A uTildeNext - (w - kktVec c b)‖ ^ 2 ≤
        (rho * ‖idAddKktLinOp P A uTilde - (w - kktVec c b)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      rw [leastSquaresObj_apply, leastSquaresObj_apply] at hobj_le
      linarith
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs

/-- Inexact resolvent residual $\epsilon^k = \tilde{u}^{k+1} - (I + M)^{-1}(w^k - q)$
for an initial state `st₀` (`main.tex:908` & `997`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdResolventErrorFrom {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (st₀ : DRGDState n m) (k : ℕ) : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
    invIdAddKktLinOp P A ((drgdSeqFrom P A c b η st₀ k).w - kktVec c b)

/-- Evaluation formula for `drgdResolventErrorFrom`. -/
theorem drgdResolventErrorFrom_apply {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (st₀ : DRGDState n m) (k : ℕ) :
    drgdResolventErrorFrom P A c b η st₀ k =
      (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
        invIdAddKktLinOp P A ((drgdSeqFrom P A c b η st₀ k).w - kktVec c b) := rfl

/-- Inexact resolvent residual from zero initial state (`drgdInitState`). -/
@[expose, nolint defsWithUnderscore] noncomputable def drgdResolventError {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  drgdResolventErrorFrom P A c b η (drgdInitState n m) k

/-- Definitional unfolding of `drgdResolventError`. -/
theorem drgdResolventError_def {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (k : ℕ) :
    drgdResolventError P A c b η k =
      drgdResolventErrorFrom P A c b η (drgdInitState n m) k := rfl

/-- Rewriting Algorithm 2 from `st₀` in Corollary 5's inexact DR form (`main.tex:912-917`). -/
theorem drgdSeqFrom_w_succ_eq_inexactDR {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (st₀ : DRGDState n m) (k : ℕ) :
    (drgdSeqFrom P A c b η st₀ (k + 1)).w =
      (drgdSeqFrom P A c b η st₀ k).w + (1 : ℝ) •
        (MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (kktCone n m)) 1
          ((2 : ℝ) • (MonotoneOperator.resolvent
            (MonotoneOperator.shiftValOp
              (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)) 1
            (drgdSeqFrom P A c b η st₀ k).w +
              drgdResolventErrorFrom P A c b η st₀ k) -
            (drgdSeqFrom P A c b η st₀ k).w) + 0 -
          (MonotoneOperator.resolvent
            (MonotoneOperator.shiftValOp
              (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)) 1
            (drgdSeqFrom P A c b η st₀ k).w +
              drgdResolventErrorFrom P A c b η st₀ k)) := by
  rw [drgdResolventErrorFrom_apply, resolvent_kktAffineOp_eq_invIdAdd hP A c b, add_sub_cancel,
    resolvent_normalCone_kktCone, add_zero, one_smul, drgdSeqFrom_succ, drgdStep_apply]
  dsimp only
  rw [two_smul, two_smul]

/-- Specialization of `drgdSeqFrom_w_succ_eq_inexactDR` to `drgdInitState`. -/
theorem drgdSeq_w_succ_eq_inexactDR {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℕ → ℝ) (k : ℕ) :
    (drgdSeq P A c b η (k + 1)).w =
      (drgdSeq P A c b η k).w + (1 : ℝ) •
        (MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (kktCone n m)) 1
          ((2 : ℝ) • (MonotoneOperator.resolvent
            (MonotoneOperator.shiftValOp
              (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)) 1
            (drgdSeq P A c b η k).w + drgdResolventError P A c b η k) -
            (drgdSeq P A c b η k).w) + 0 -
          (MonotoneOperator.resolvent
            (MonotoneOperator.shiftValOp
              (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)) 1
            (drgdSeq P A c b η k).w + drgdResolventError P A c b η k)) :=
  drgdSeqFrom_w_succ_eq_inexactDR hP A c b η (drgdInitState n m) k

/-- Geometric convolution summability (`main.tex:995-1018`) from any initial state `st₀`. -/
theorem summable_resolvent_errorFrom_of_summable_diff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℕ → ℝ} (st₀ : DRGDState n m) {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontract : ∀ k,
      ‖idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
          ((drgdSeqFrom P A c b η st₀ k).w - kktVec c b)‖ ≤
        rho * ‖idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ k).uTilde -
          ((drgdSeqFrom P A c b η st₀ k).w - kktVec c b)‖)
    (hw_sum : Summable (fun k ↦
      ‖(drgdSeqFrom P A c b η st₀ (k + 1)).w - (drgdSeqFrom P A c b η st₀ k).w‖)) :
    Summable (fun k ↦ ‖drgdResolventErrorFrom P A c b η st₀ k‖) := by
  let w : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin m) := fun k ↦ (drgdSeqFrom P A c b η st₀ k).w
  let d : ℕ → ℝ := fun k ↦
    ‖idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde - (w k - kktVec c b)‖
  let δ : ℕ → ℝ := fun k ↦
    if k = 0 then ‖idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ 0).uTilde - (w 0 - kktVec c b)‖
    else ‖w k - w (k - 1)‖
  have hd_rec : ∀ k, d k ≤ ∑ j ∈ Finset.range (k + 1), rho ^ (k + 1 - j) * δ j := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_one, δ,
        ↓reduceIte]
      exact hcontract 0
    | succ k ih =>
      have htri :
          ‖idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
              (w (k + 1) - kktVec c b)‖ ≤ d k + δ (k + 1) := by
        have heq : idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
            (w (k + 1) - kktVec c b) =
            (idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
              (w k - kktVec c b)) - (w (k + 1) - w k) := by abel
        rw [heq]
        simpa [d, δ] using norm_sub_le
          (idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde - (w k - kktVec c b))
          (w (k + 1) - w k)
      have hstep : d (k + 1) ≤ rho * (d k + δ (k + 1)) :=
        (hcontract (k + 1)).trans (mul_le_mul_of_nonneg_left htri hrho0)
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
      have hmul_ih : rho * d k ≤
          ∑ j ∈ Finset.range (k + 1), rho ^ (k + 1 + 1 - j) * δ j := by
        calc rho * d k
            ≤ rho * ∑ j ∈ Finset.range (k + 1), rho ^ (k + 1 - j) * δ j :=
              mul_le_mul_of_nonneg_left ih hrho0
          _ = ∑ j ∈ Finset.range (k + 1), rho * (rho ^ (k + 1 - j) * δ j) :=
              Finset.mul_sum _ _ _
          _ = ∑ j ∈ Finset.range (k + 1), rho ^ (k + 1 + 1 - j) * δ j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj_le : j ≤ k + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
              rw [Nat.sub_add_comm hj_le, pow_succ', mul_assoc]
      have hdist : rho * (d k + δ (k + 1)) = rho * d k + rho * δ (k + 1) := mul_add _ _ _
      linarith
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ by
    dsimp only [δ]; split_ifs <;> exact norm_nonneg _
  have hδ_sum : Summable δ := by
    rw [← summable_nat_add_iff 1]
    convert hw_sum using 1
    ext k; rfl
  have hgeom_sum : Summable (fun k ↦ rho ^ (k + 1)) :=
    (summable_geometric_of_lt_one hrho0 hrho1).comp_injective (add_left_injective 1)
  have hconv_sum : Summable (fun k ↦ ∑ j ∈ Finset.range (k + 1), rho ^ (k + 1 - j) * δ j) := by
    refine summable_of_sum_range_le
      (c := (∑' m, rho ^ (m + 1)) * (∑' j, δ j))
      (fun k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hrho0 _) (hδ0 j))
      fun N ↦ ?_
    have hswap : (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), rho ^ (k + 1 - j) * δ j) =
        ∑ j ∈ Finset.range N, (∑ k ∈ Finset.Ico j N, rho ^ (k + 1 - j)) * δ j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢; omega
      · intro _ _; rfl
      · intro _ _; rfl
      · intro _ _; rfl
    rw [hswap]
    have hinner : ∀ j ∈ Finset.range N,
        (∑ k ∈ Finset.Ico j N, rho ^ (k + 1 - j)) * δ j ≤ (∑' m, rho ^ (m + 1)) * δ j := by
      intro j hj
      have hj_le : j ≤ N := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hshift : (∑ k ∈ Finset.Ico j N, rho ^ (k + 1 - j)) =
          ∑ m ∈ Finset.range (N - j), rho ^ (m + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1; omega
      rw [hshift]
      exact mul_le_mul_of_nonneg_right
        (hgeom_sum.sum_le_tsum (Finset.range (N - j)) fun _ _ ↦ pow_nonneg hrho0 _) (hδ0 j)
    calc ∑ j ∈ Finset.range N, (∑ k ∈ Finset.Ico j N, rho ^ (k + 1 - j)) * δ j
        ≤ ∑ j ∈ Finset.range N, (∑' m, rho ^ (m + 1)) * δ j := Finset.sum_le_sum hinner
      _ = (∑' m, rho ^ (m + 1)) * ∑ j ∈ Finset.range N, δ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (∑' m, rho ^ (m + 1)) * (∑' j, δ j) :=
          mul_le_mul_of_nonneg_left (hδ_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ hδ0 _)
            (tsum_nonneg fun _ ↦ pow_nonneg hrho0 _)
  have hd_sum : Summable d := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd_rec hconv_sum
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hd_sum
  have herr_eq : drgdResolventErrorFrom P A c b η st₀ k =
      invIdAddKktLinOp P A
        (idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde - (w k - kktVec c b)) := by
    rw [drgdResolventErrorFrom_apply]
    conv_rhs => rw [map_sub, invIdAddKktLinOp_id_add_kktLinOp hP A]
  rw [herr_eq]
  exact norm_invIdAddKktLinOp_le hP A _

/-- Geometric convolution summability from zero initial state (`drgdInitState`). -/
theorem summable_resolvent_error_of_summable_diff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℕ → ℝ} {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontract : ∀ k,
      ‖idAddKktLinOp P A (drgdSeq P A c b η (k + 1)).uTilde -
          ((drgdSeq P A c b η k).w - kktVec c b)‖ ≤
        rho * ‖idAddKktLinOp P A (drgdSeq P A c b η k).uTilde -
          ((drgdSeq P A c b η k).w - kktVec c b)‖)
    (hw_sum : Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖)) :
    Summable (fun k ↦ ‖drgdResolventError P A c b η k‖) :=
  summable_resolvent_errorFrom_of_summable_diff hP A c b (drgdInitState n m)
    hrho0 hrho1 hcontract hw_sum

end WolfeAndErrors

end Papers.arxiv_2508_11869

end
