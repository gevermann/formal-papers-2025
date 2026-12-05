module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2508_16817.Conditioning
public import Papers.arxiv_2508_16817.GlobalConvergence

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Strong Contraction, Basin of Quadratic Convergence, and Step Complexity of DEER

Formalization of Section 4 and Appendices F, H, and K.1 of
`arXiv:2508.16817` (`arXiv:2508.16817`, 2026-02-07 source snapshot).

## Main declarations

- **General-norm & constant-metric strong contraction (Appendix F)**: `trajNormEquiv`,
  `conjOpEquiv`, `metricTrajNorm`, `deer_converges_contraction_of_equiv`,
  `deer_converges_constant_metric`.
- **Quadratic basin & residual shrinkage (`\label{theorem:basin_size}`, Appendix H)**:
  `norm_residual_deerStep_le_of_lipschitz`, `deer_linear_exact_one_step`,
  `deer_quadratic_basin_of_plBound`, `deer_quadratic_basin_of_meritPLConst`,
  `deer_quadratic_basin_of_meritPLConst_half`, `deer_quadratic_basin_of_lleRegularity`,
  `deer_quadratic_basin_of_lleRegularity_zero`, `deer_quadratic_basin_of_lleRegularity_half`.
- **Step complexity & repaired scaling bounds (Appendices F, K.1)**:
  `quadratic_steps_to_tol`, `deer_steps_to_quadratic_basin_of_contraction`,
  `deer_steps_to_quadratic_basin_of_constant_metric`, `two_phase_step_count_iff`.

## Source correspondence

- `04_rates.tex`, `\label{eq:basin_of_q_convergence_size}`:
  `deer_quadratic_basin_of_plBound`, `deer_quadratic_basin_of_meritPLConst`,
  `deer_quadratic_basin_of_lleRegularity`, `deer_quadratic_basin_of_lleRegularity_zero`,
  `deer_linear_exact_one_step`, `quadratic_steps_to_tol`.
- `07_appendix.tex`, Appendix F:
  `deer_converges_contraction_of_equiv`, `deer_converges_constant_metric`,
  `deer_steps_to_quadratic_basin_of_contraction`,
  `deer_steps_to_quadratic_basin_of_constant_metric`.
- `07_appendix.tex`, Appendix H: `norm_residual_deerStep_le_of_lipschitz`,
  `deer_quadratic_basin_of_meritPLConst_half`, `deer_quadratic_basin_of_lleRegularity_half`.
- `07_appendix.tex`, Appendix K.1: `two_phase_step_count_iff`.

## Formalization notes

- In `07_appendix.tex` (Appendix F, "Number of Steps to reach basin of quadratic convergence"), the
  step-count bound $k_Q \le \log(1/\beta) \cdot \log(e^\lambda \|\mathbf{e}^{(0)}\| L / \mu)$
  multiplies by $\log(1/\beta)$ instead of dividing by $\log(1/\beta)$, uses $e^\lambda$ in place
  of $1 + e^\lambda$ (for $\|\mathbf{J}\| \le 1 + \|\mathbf{N}\|$), omits metric conditioning when
  $M \ne I$, and omits the factor $2$ in the $2\mu/L$ radius. Repaired bounds are proved in
  `deer_steps_to_quadratic_basin_of_contraction` and
  `deer_steps_to_quadratic_basin_of_constant_metric`.
- In `07_appendix.tex` (Appendix K.1), solving
  $\mu/L = \chi_w \beta^k \|\mathbf{r}_0\|$ gives
  $k = \log(\chi_w L \|\mathbf{r}_0\| / \mu) / \log(1/\beta) = -(1/\log \beta) \log(\dots)$ rather
  than $(1/\log \beta) \log(\dots)$, which is negative for $\beta \in (0, 1)$ when starting outside
  the basin. The repaired equivalence is proved in `two_phase_step_count_iff`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

/-! ### Section 1: Strong-Contraction Global Convergence in General & Metric Norms (Appendix F) -/

noncomputable section StrongContractionGeneralNorm

variable {T D : ℕ}

/-- Trajectory norm induced on `EuclideanSpace ℝ (Fin T × Fin D)` by a continuous linear
equivalence `Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E` via `ℓ₂`-stacking across `Fin T`. -/
def trajNormEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (v : EuclideanSpace ℝ (Fin T × Fin D)) : ℝ :=
  ‖(WithLp.toLp 2 (fun t : Fin T ↦ Φ (blockVec v t)) : PiLp 2 (fun _ : Fin T ↦ E))‖

theorem trajNormEquiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    trajNormEquiv Φ v =
      ‖(WithLp.toLp 2 (fun t : Fin T ↦ Φ (blockVec v t)) : PiLp 2 (fun _ : Fin T ↦ E))‖ := rfl

theorem trajNormEquiv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    0 ≤ trajNormEquiv Φ v := norm_nonneg _

@[simp, grind =] theorem trajNormEquiv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) :
    trajNormEquiv Φ (0 : EuclideanSpace ℝ (Fin T × Fin D)) = 0 := by
  rw [trajNormEquiv_def]
  have h0 : (WithLp.toLp 2 (fun t : Fin T ↦ Φ (blockVec (0 : EuclideanSpace ℝ (Fin T × Fin D)) t)) :
      PiLp 2 (fun _ : Fin T ↦ E)) = 0 := by ext t; simp
  rw [h0, norm_zero]

/-- Conjugate a `D × D` matrix `A` to a bounded linear operator `Φ ∘ A ∘ Φ⁻¹` on `E`. -/
def conjOpEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (A : Matrix (Fin D) (Fin D) ℝ) : E →L[ℝ] E :=
  Φ.toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp Φ.symm.toContinuousLinearMap)

theorem conjOpEquiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (A : Matrix (Fin D) (Fin D) ℝ) :
    conjOpEquiv Φ A =
      Φ.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp Φ.symm.toContinuousLinearMap) := rfl

@[simp, grind =] theorem conjOpEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (A : Matrix (Fin D) (Fin D) ℝ) (y : E) :
    conjOpEquiv Φ A y = Φ ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (Φ.symm y)) := rfl

@[simp, grind =] theorem conjOpEquiv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) :
    conjOpEquiv Φ (0 : Matrix (Fin D) (Fin D) ℝ) = 0 := by ext y; simp

@[simp, grind =] theorem conjOpEquiv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) :
    conjOpEquiv Φ (1 : Matrix (Fin D) (Fin D) ℝ) = ContinuousLinearMap.id ℝ E := by
  ext y; simp

private lemma conjOpEquiv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (A B : Matrix (Fin D) (Fin D) ℝ) :
    conjOpEquiv Φ (A * B) = (conjOpEquiv Φ A).comp (conjOpEquiv Φ B) := by
  ext y
  simp only [conjOpEquiv_apply, ContinuousLinearMap.comp_apply, map_mul,
    mul_apply_eq_comp, Φ.symm_apply_apply]

private lemma chainOp_conjOpEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (t k : ℕ) :
    chainOp (fun j ↦ conjOpEquiv Φ (J j)) t k = conjOpEquiv Φ (chainProd J t k) := by
  induction k generalizing t with
  | zero => rw [chainOp_zero, chainProd_zero, conjOpEquiv_one]
  | succ k ih =>
    rw [chainOp_succ, chainProd_succ, ih (t - 1)]
    by_cases ht : t < T
    · rw [dite_eq_left ht, dite_eq_left ht, conjOpEquiv_mul]
    · rw [dite_eq_right ht, dite_eq_right ht, Matrix.zero_mul, conjOpEquiv_zero,
        ContinuousLinearMap.zero_comp]

private lemma trajNormEquiv_two_sided {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    trajNormEquiv Φ v ≤ ‖Φ.toContinuousLinearMap‖ * ‖v‖ ∧
      ‖v‖ ≤ ‖Φ.symm.toContinuousLinearMap‖ * trajNormEquiv Φ v := by
  refine ⟨?_, ?_⟩
  · refine (sq_le_sq₀ (trajNormEquiv_nonneg Φ v)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [trajNormEquiv_def, PiLp.norm_sq_eq_of_L2, mul_pow, norm_sq_eq_sum_norm_sq_blockVec,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Φ.toContinuousLinearMap.le_opNorm (blockVec v t)) 2
  · refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (trajNormEquiv_nonneg Φ v))).mp ?_
    rw [trajNormEquiv_def, norm_sq_eq_sum_norm_sq_blockVec, mul_pow, PiLp.norm_sq_eq_of_L2,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hv : blockVec v t = Φ.symm (Φ (blockVec v t)) := (Φ.symm_apply_apply _).symm
    conv_lhs => rw [hv]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Φ.symm.toContinuousLinearMap.le_opNorm _) 2

private def conjOpMatCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) :
    Matrix (Fin D) (Fin D) ℝ →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := conjOpEquiv Φ
      map_add' := fun A B ↦ by ext y; simp [conjOpEquiv_apply, map_add]
      map_smul' := fun c A ↦ by ext y; simp [conjOpEquiv_apply, map_smul] }

private lemma lift_jacMatrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E)
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (w : EuclideanSpace ℝ (Fin T × Fin D)) :
    (WithLp.toLp 2 (fun t : Fin T ↦ Φ (blockVec ((jacMatrix J)⁻¹.toEuclideanLin w) t)) :
      PiLp 2 (fun _ : Fin T ↦ E)) =
      jacOpInv (fun t ↦ conjOpEquiv Φ (J t))
        (WithLp.toLp 2 (fun t : Fin T ↦ Φ (blockVec w t))) := by
  let x : EuclideanSpace ℝ (Fin T × Fin D) := (jacMatrix J)⁻¹.toEuclideanLin w
  let y : PiLp 2 (fun _ : Fin T ↦ E) := WithLp.toLp 2 (fun t : Fin T ↦ Φ (blockVec x t))
  have hdet : IsUnit (jacMatrix J).det :=
    (jacMatrix J).isUnit_iff_isUnit_det.mp (isUnit_jacMatrix J)
  have hjx : (jacMatrix J).toEuclideanLin x = w := by
    change (jacMatrix J).toEuclideanLin ((jacMatrix J)⁻¹.toEuclideanLin w) = w
    rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hdet]
    exact WithLp.ofLp_injective 2 (by simp)
  have hjac : jacOp (fun t ↦ conjOpEquiv Φ (J t)) y =
      WithLp.toLp 2 (fun t : Fin T ↦ Φ (blockVec w t)) := by
    ext i
    rw [jacOp_apply, WithLp.ofLp_toLp]
    change Φ (blockVec x i) -
      (if hi : 0 < i.val then conjOpEquiv Φ (J i) (Φ (blockVec x ⟨i.val - 1, by omega⟩)) else 0) =
      Φ (blockVec w i)
    rw [← hjx, blockVec_jacMatrix_toEuclideanLin, map_sub]
    congr 1
    by_cases hi : 0 < i.val
    · rw [dite_eq_left hi, conjOpEquiv_apply, Φ.symm_apply_apply, prevState_of_pos 0 x hi]
      rfl
    · have hi0 : i.val = 0 := Nat.eq_zero_of_not_pos hi
      rw [dite_eq_right hi, prevState_of_val_eq_zero 0 x hi0, map_zero, map_zero]
  have hcomp := congr_arg (jacOpInv (fun t ↦ conjOpEquiv Φ (J t))) hjac
  change ((jacOpInv (fun t ↦ conjOpEquiv Φ (J t))).comp
    (jacOp (fun t ↦ conjOpEquiv Φ (J t)))) y = _ at hcomp
  rwa [jacOpInv_comp_jacOp, ContinuousLinearMap.id_apply] at hcomp

private lemma norm_lift_subdiagMatrix_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (K : Fin T → Matrix (Fin D) (Fin D) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ t : Fin T, 0 < t.val → ‖conjOpEquiv Φ (K t)‖ ≤ M)
    (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    trajNormEquiv Φ ((subdiagMatrix K).toEuclideanLin v) ≤ M * trajNormEquiv Φ v := by
  refine (sq_le_sq₀ (trajNormEquiv_nonneg Φ _)
    (mul_nonneg hM (trajNormEquiv_nonneg Φ v))).mp ?_
  rw [trajNormEquiv_def, trajNormEquiv_def, PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum]
  have hblock : ∀ i : Fin T,
      ‖Φ (blockVec ((subdiagMatrix K).toEuclideanLin v) i)‖ ^ 2 ≤
        if hi : 0 < i.val then M ^ 2 * ‖Φ (blockVec v ⟨i.val - 1, by omega⟩)‖ ^ 2 else 0 := by
    intro i
    rw [blockVec_toEuclideanLin]
    have hsum :
        (∑ j : Fin T, (Matrix.prodBlock (subdiagMatrix K) i j).toEuclideanLin (blockVec v j)) =
          if hi : 0 < i.val then (K i).toEuclideanLin (blockVec v ⟨i.val - 1, by omega⟩)
          else 0 := by
      by_cases hi : 0 < i.val
      · rw [dite_eq_left hi]
        let j₀ : Fin T := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · rw [prodBlock_subdiagMatrix, ite_eq_left (by dsimp [j₀]; omega)]
        · intro j _ hj
          rw [prodBlock_subdiagMatrix, ite_eq_right (fun heq ↦ hj (Fin.ext (by dsimp [j₀]; omega))),
            map_zero, LinearMap.zero_apply]
        · exact fun hj ↦ absurd (Finset.mem_univ j₀) hj
      · rw [dite_eq_right hi]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [prodBlock_subdiagMatrix, ite_eq_right (by omega), map_zero, LinearMap.zero_apply]
    rw [hsum]
    by_cases hi : 0 < i.val
    · rw [dite_eq_left hi, dite_eq_left hi]
      have hact : Φ ((K i).toEuclideanLin (blockVec v ⟨i.val - 1, by omega⟩)) =
          conjOpEquiv Φ (K i) (Φ (blockVec v ⟨i.val - 1, by omega⟩)) := by
        rw [conjOpEquiv_apply, Φ.symm_apply_apply]; rfl
      rw [hact, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((conjOpEquiv Φ (K i)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hK i hi) (norm_nonneg _))) 2
    · rw [dite_eq_right hi, dite_eq_right hi, map_zero, norm_zero, zero_pow two_ne_zero]
  refine (Finset.sum_le_sum fun i _ ↦ hblock i).trans ?_
  let S : Finset (Fin T) := Finset.univ.filter (fun i : Fin T ↦ 0 < i.val)
  let prevIdx : Fin T → Fin T := fun i ↦ ⟨i.val - 1, by omega⟩
  have hfilt : (∑ i : Fin T,
      if hi : 0 < i.val then M ^ 2 * ‖Φ (blockVec v ⟨i.val - 1, by omega⟩)‖ ^ 2 else 0) =
      ∑ i ∈ S, M ^ 2 * ‖Φ (blockVec v (prevIdx i))‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < i.val <;> simp [hi, prevIdx]
  have hinj : Set.InjOn prevIdx ↑S := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp [prevIdx] at this; omega)
  rw [hfilt, ← Finset.sum_image (f := fun j : Fin T ↦ M ^ 2 * ‖Φ (blockVec v j)‖ ^ 2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity

private lemma continuous_stepJacobian_line
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t)) (s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D))
    (t : Fin T) :
    Continuous (fun τ : ℝ ↦ stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t)) := by
  let M_clm : (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) →L[ℝ]
      Matrix (Fin D) (Fin D) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ Matrix.toEuclideanLin.symm (L : _ →ₗ[ℝ] _)
        map_add' := fun L₁ L₂ ↦ by simp [map_add]
        map_smul' := fun c L ↦ by simp [map_smul] }
  have hprev_cont : Continuous (fun τ : ℝ ↦ prevState 0 (s₂ + τ • (s₁ - s₂)) t) := by
    by_cases ht : t.val = 0
    · have hconst : (fun τ : ℝ ↦ prevState 0 (s₂ + τ • (s₁ - s₂)) t) = fun _ ↦ 0 :=
        funext fun τ ↦ prevState_of_val_eq_zero 0 _ ht
      rw [hconst]; exact continuous_const
    · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero ht
      rw [show (fun τ : ℝ ↦ prevState 0 (s₂ + τ • (s₁ - s₂)) t) =
          fun τ ↦ prevStateCLM t ht_pos (s₂ + τ • (s₁ - s₂)) from
        funext fun τ ↦ (prevStateCLM_eq_prevState 0 _ ht_pos).symm]
      exact (prevStateCLM t ht_pos).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
  rw [show (fun τ : ℝ ↦ stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t)) =
      fun τ ↦ M_clm (fderiv ℝ (f t) (prevState 0 (s₂ + τ • (s₁ - s₂)) t)) from rfl]
  exact M_clm.continuous.comp (((hf t).continuous_fderiv one_ne_zero).comp hprev_cont)

private lemma norm_conjOp_avg_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t)) (gJ : ℕ → ℝ)
    (hchain : ∀ (s : EuclideanSpace ℝ (Fin T × Fin D)) (t k : ℕ), k ≤ t → t < T →
      ‖conjOpEquiv Φ (chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k)‖ ≤ gJ k)
    (sStar s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) (ht : 0 < t.val) :
    ‖conjOpEquiv Φ (∫ τ in (0 : ℝ)..1,
      stepJacobian f t (prevState 0 (sStar + τ • (s - sStar)) t) -
        stepJacobian f t (prevState 0 s t))‖ ≤ 2 * gJ 1 := by
  have _ : Module.Finite ℝ E := Φ.toLinearEquiv.finiteDimensional
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let G : ℝ → Matrix (Fin D) (Fin D) ℝ := fun τ ↦
    stepJacobian f t (prevState 0 (sStar + τ • (s - sStar)) t) - stepJacobian f t (prevState 0 s t)
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 :=
    ((continuous_stepJacobian_line f hf s sStar t).sub continuous_const).intervalIntegrable 0 1
  have hcomm := ((conjOpMatCLM Φ).intervalIntegral_comp_comm hG_int).symm
  have hnorm : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖conjOpMatCLM Φ (G τ)‖ ≤ 2 * gJ 1 := fun τ _ ↦ by
    change ‖conjOpEquiv Φ (stepJacobian f t (prevState 0 (sStar + τ • (s - sStar)) t) -
      stepJacobian f t (prevState 0 s t))‖ ≤ 2 * gJ 1
    have hsub : conjOpEquiv Φ (stepJacobian f t (prevState 0 (sStar + τ • (s - sStar)) t) -
        stepJacobian f t (prevState 0 s t)) =
        conjOpEquiv Φ (stepJacobian f t (prevState 0 (sStar + τ • (s - sStar)) t)) -
          conjOpEquiv Φ (stepJacobian f t (prevState 0 s t)) := by
      ext y; simp [conjOpEquiv_apply, map_sub]
    have h1 : ‖conjOpEquiv Φ (stepJacobian f t (prevState 0 (sStar + τ • (s - sStar)) t))‖ ≤
        gJ 1 := by
      have hc := hchain (sStar + τ • (s - sStar)) t.val 1 ht t.isLt
      rwa [chainProd_one, dite_eq_left_of_eq_true (eq_true t.isLt), Fin.eta] at hc
    have h2 : ‖conjOpEquiv Φ (stepJacobian f t (prevState 0 s t))‖ ≤ gJ 1 := by
      have hc := hchain s t.val 1 ht t.isLt
      rwa [chainProd_one, dite_eq_left_of_eq_true (eq_true t.isLt), Fin.eta] at hc
    rw [hsub]; exact (norm_sub_le _ _).trans (by linarith)
  change ‖conjOpMatCLM Φ (∫ τ in (0 : ℝ)..1, G τ)‖ ≤ 2 * gJ 1
  rw [hcomm]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm

/-- **General-norm global contraction theorem**:
for any continuous linear equivalence `Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E` (inducing
`trajNormEquiv Φ` on trajectories and `conjOpEquiv Φ` on step-Jacobian products), if
`‖conjOpEquiv Φ (chainProd ... t k)‖ ≤ gJ k` for all `k ≤ t < T` and
`2 * gJ 1 * (∑ j ∈ Finset.range T, gJ j) ≤ β` with `0 ≤ β < 1`, then DEER converges globally to
`trueTrajectory f s₀` with rate `β` in `trajNormEquiv Φ` (and with metric condition factor in the
Euclidean norm). -/
theorem deer_converges_contraction_of_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (gJ : ℕ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hchain : ∀ (s : EuclideanSpace ℝ (Fin T × Fin D)) (t k : ℕ), k ≤ t → t < T →
      ‖conjOpEquiv Φ (chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k)‖ ≤ gJ k)
    (hcond : 2 * gJ 1 * (∑ j ∈ Finset.range T, gJ j) ≤ β)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ) :
    trajNormEquiv Φ (deerIter f s₀ sInit i - trueTrajectory f s₀) ≤
        β ^ i * trajNormEquiv Φ (sInit - trueTrajectory f s₀) ∧
      ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
        (‖Φ.symm.toContinuousLinearMap‖ * ‖Φ.toContinuousLinearMap‖) * β ^ i *
          ‖sInit - trueTrajectory f s₀‖ ∧
      Filter.Tendsto (fun k : ℕ ↦ deerIter f s₀ sInit k) Filter.atTop
        (nhds (trueTrajectory f s₀)) := by
  let sStar := trueTrajectory f s₀
  have hstep : ∀ s : EuclideanSpace ℝ (Fin T × Fin D),
      trajNormEquiv Φ (deerStep f s₀ s - sStar) ≤ β * trajNormEquiv Φ (s - sStar) := fun s ↦ by
    by_cases hT : T ≤ 1
    · have hsub0 : residualJacobian f s - avgJacobian f sStar s = 0 := by
        rw [residualJacobian_sub_avgJacobian_eq_subdiagMatrix f hf sStar s,
          Matrix.prodBlock_ext_iff]
        intro a b
        rw [prodBlock_subdiagMatrix, Matrix.prodBlock_zero]
        have ha0 : a.val = 0 := by omega
        simp [ha0]
      have hzero : deerStep f s₀ s - sStar = 0 := by
        rw [deerStep_sub_trueTrajectory_eq f hf s₀ s, hsub0, Matrix.mul_zero, map_zero,
          LinearMap.zero_apply]
      rw [hzero, trajNormEquiv_zero]
      exact mul_nonneg hβ₀ (trajNormEquiv_nonneg Φ _)
    · have hT1 : 1 < T := Nat.lt_of_not_le hT
      have hg1_nn : 0 ≤ gJ 1 := (norm_nonneg _).trans (hchain s 1 1 le_rfl hT1)
      let J_s : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦ stepJacobian f t (prevState 0 s t)
      let K : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦ ∫ τ in (0 : ℝ)..1,
        stepJacobian f t (prevState 0 (sStar + τ • (s - sStar)) t) -
          stepJacobian f t (prevState 0 s t)
      have hrec : deerStep f s₀ s - sStar =
          (jacMatrix J_s)⁻¹.toEuclideanLin ((subdiagMatrix K).toEuclideanLin (s - sStar)) := by
        rw [deerStep_sub_trueTrajectory_eq f hf s₀ s,
          residualJacobian_sub_avgJacobian_eq_subdiagMatrix f hf sStar s, residualJacobian_def,
          Matrix.mul_toEuclideanLin_apply]
      have hG_nonneg : 0 ≤ ∑ j ∈ Finset.range T, gJ j := Finset.sum_nonneg fun k hk ↦
        (norm_nonneg _).trans (hchain s k k le_rfl (Finset.mem_range.mp hk))
      have hinv_op : ‖jacOpInv (fun t ↦ conjOpEquiv Φ (J_s t))‖ ≤ ∑ j ∈ Finset.range T, gJ j :=
        opNorm_jacOpInv_le_sum (fun t ↦ conjOpEquiv Φ (J_s t)) gJ fun t k hkt ht ↦ by
          rw [chainOp_conjOpEquiv]; exact hchain s t k hkt ht
      have hK_norm := norm_lift_subdiagMatrix_le Φ K (mul_nonneg zero_le_two hg1_nn)
        (norm_conjOp_avg_sub_le Φ f hf gJ hchain sStar s) (s - sStar)
      rw [hrec, trajNormEquiv_def, lift_jacMatrix_inv Φ J_s]
      calc ‖jacOpInv (fun t ↦ conjOpEquiv Φ (J_s t)) (WithLp.toLp 2 fun t ↦
              Φ (blockVec ((subdiagMatrix K).toEuclideanLin (s - sStar)) t))‖
          ≤ ‖jacOpInv (fun t ↦ conjOpEquiv Φ (J_s t))‖ *
              trajNormEquiv Φ ((subdiagMatrix K).toEuclideanLin (s - sStar)) :=
            (jacOpInv (fun t ↦ conjOpEquiv Φ (J_s t))).le_opNorm _
        _ ≤ (∑ j ∈ Finset.range T, gJ j) * (2 * gJ 1 * trajNormEquiv Φ (s - sStar)) :=
            mul_le_mul hinv_op hK_norm (trajNormEquiv_nonneg Φ _) hG_nonneg
        _ = (2 * gJ 1 * (∑ j ∈ Finset.range T, gJ j)) * trajNormEquiv Φ (s - sStar) := by ring
        _ ≤ β * trajNormEquiv Φ (s - sStar) :=
            mul_le_mul_of_nonneg_right hcond (trajNormEquiv_nonneg Φ _)
  have hiter : ∀ k : ℕ, trajNormEquiv Φ (deerIter f s₀ sInit k - sStar) ≤
      β ^ k * trajNormEquiv Φ (sInit - sStar) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [deerIter_succ, pow_succ']
      exact (hstep _).trans ((mul_le_mul_of_nonneg_left ih hβ₀).trans_eq (mul_assoc _ _ _).symm)
  have htwo1 := (trajNormEquiv_two_sided Φ (sInit - sStar)).1
  have heuc : ∀ k : ℕ, ‖deerIter f s₀ sInit k - sStar‖ ≤
      (‖Φ.symm.toContinuousLinearMap‖ * ‖Φ.toContinuousLinearMap‖) * β ^ k *
        ‖sInit - sStar‖ := fun k ↦ by
    have htwo2 := (trajNormEquiv_two_sided Φ (deerIter f s₀ sInit k - sStar)).2
    calc ‖deerIter f s₀ sInit k - sStar‖
        ≤ ‖Φ.symm.toContinuousLinearMap‖ * trajNormEquiv Φ (deerIter f s₀ sInit k - sStar) := htwo2
      _ ≤ ‖Φ.symm.toContinuousLinearMap‖ * (β ^ k * trajNormEquiv Φ (sInit - sStar)) :=
          mul_le_mul_of_nonneg_left (hiter k) (norm_nonneg _)
      _ ≤ ‖Φ.symm.toContinuousLinearMap‖ *
            (β ^ k * (‖Φ.toContinuousLinearMap‖ * ‖sInit - sStar‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htwo1 (pow_nonneg hβ₀ k))
            (norm_nonneg _)
      _ = (‖Φ.symm.toContinuousLinearMap‖ * ‖Φ.toContinuousLinearMap‖) * β ^ k *
            ‖sInit - sStar‖ := by ring
  refine ⟨hiter i, heuc i, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun k : ℕ ↦
      (‖Φ.symm.toContinuousLinearMap‖ * ‖Φ.toContinuousLinearMap‖) * β ^ k * ‖sInit - sStar‖)
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
  · simpa only [sStar, mul_assoc] using heuc k
  · simpa only [mul_zero, zero_mul] using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁)).mul
        tendsto_const_nhds

/-- Weighted trajectory norm `‖v‖_M := ‖(blockDiagMatrix (fun _ ↦ M))^{1/2} v‖₂` induced by
a positive-definite state metric `M : Matrix (Fin D) (Fin D) ℝ`. -/
def metricTrajNorm (M : Matrix (Fin D) (Fin D) ℝ) (v : EuclideanSpace ℝ (Fin T × Fin D)) : ℝ :=
  Matrix.weightedNorm (blockDiagMatrix (fun _ : Fin T ↦ M)) v

theorem metricTrajNorm_def (M : Matrix (Fin D) (Fin D) ℝ) (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    metricTrajNorm M v = Matrix.weightedNorm (blockDiagMatrix (fun _ : Fin T ↦ M)) v := rfl

private lemma metricTrajNorm_eq_trajNormEquiv_cfcSqrt {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef)
    (hS_det : (CFC.sqrt M).det ≠ 0) (v : EuclideanSpace ℝ (Fin T × Fin D)) :
    metricTrajNorm M v = trajNormEquiv (Matrix.toEuclideanCLE (CFC.sqrt M) hS_det) v := by
  let S : Matrix (Fin D) (Fin D) ℝ := CFC.sqrt M
  let Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) := Matrix.toEuclideanCLE S hS_det
  have hS_sym : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hgram : (blockDiagMatrix (fun _ : Fin T ↦ S))ᵀ * blockDiagMatrix (fun _ : Fin T ↦ S) =
      blockDiagMatrix (fun _ : Fin T ↦ M) := by
    rw [blockDiagMatrix_transpose, blockDiagMatrix_mul]
    congr 1; funext _; rw [hS_sym, hS_sq]
  rw [metricTrajNorm_def, Matrix.weightedNorm_eq_norm_toEuclideanLin hgram, trajNormEquiv_def]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum_norm_sq_blockVec, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hblk : blockVec ((blockDiagMatrix (fun _ : Fin T ↦ S)).toEuclideanLin v) t =
      Φ (blockVec v t) := by
    rw [blockVec_toEuclideanLin, Finset.sum_eq_single t]
    · rw [prodBlock_blockDiagMatrix, ite_eq_left rfl]
      exact (Matrix.toEuclideanCLE_apply S hS_det (blockVec v t)).symm
    · intro j _ hj
      rw [prodBlock_blockDiagMatrix, ite_eq_right hj.symm, map_zero, LinearMap.zero_apply]
    · exact fun ht ↦ absurd (Finset.mem_univ t) ht
  rw [hblk]

private lemma cfcSqrt_opNorm_inv_mul_opNorm {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) :
    ‖(CFC.sqrt M)⁻¹‖ * ‖CFC.sqrt M‖ = Real.sqrt M.l2CondNumber := by
  let S : Matrix (Fin D) (Fin D) ℝ := CFC.sqrt M
  have hS_sym : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have h1 : Sᵀ * S = M := by rw [hS_sym, hS_sq]
  have h2 : (S⁻¹)ᵀ * S⁻¹ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_sym, ← hS_sq, Matrix.mul_inv_rev]
  have hsq1 : ‖S‖ ^ 2 = ‖M‖ := by rw [← Matrix.l2_opNorm_transpose_mul_self, h1]
  have hsq2 : ‖S⁻¹‖ ^ 2 = ‖M⁻¹‖ := by rw [← Matrix.l2_opNorm_transpose_mul_self, h2]
  rw [Matrix.l2CondNumber_def, mul_comm ‖M‖, ← hsq1, ← hsq2, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

private lemma toEuclideanCLE_symm_eq {A : Matrix (Fin D) (Fin D) ℝ} (hunit : IsUnit A)
    (hdet : A.det ≠ 0) (x : EuclideanSpace ℝ (Fin D)) :
    (Matrix.toEuclideanCLE A hdet).symm x = A⁻¹.toEuclideanLin x := by
  apply (Matrix.toEuclideanCLE A hdet).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, Matrix.toEuclideanCLE_apply,
    ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hunit)]
  exact (WithLp.ofLp_injective 2 (by simp)).symm

private lemma toEuclideanCLE_cfcSqrt_symm_norm {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef)
    (hdet : (CFC.sqrt M).det ≠ 0) :
    ‖(Matrix.toEuclideanCLE (CFC.sqrt M) hdet).symm.toContinuousLinearMap‖ *
        ‖(Matrix.toEuclideanCLE (CFC.sqrt M) hdet).toContinuousLinearMap‖ =
      Real.sqrt M.l2CondNumber := by
  let S : Matrix (Fin D) (Fin D) ℝ := CFC.sqrt M
  have hS_unit : IsUnit S := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hnorm_fwd : ‖(Matrix.toEuclideanCLE S hdet).toContinuousLinearMap‖ = ‖S‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM S]
    exact congrArg norm (by ext1 x; exact Matrix.toEuclideanCLE_apply S hdet x)
  have hnorm_inv : ‖(Matrix.toEuclideanCLE S hdet).symm.toContinuousLinearMap‖ = ‖S⁻¹‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM S⁻¹]
    exact congrArg norm (by ext1 x; exact toEuclideanCLE_symm_eq hS_unit hdet x)
  rw [hnorm_inv, hnorm_fwd, cfcSqrt_opNorm_inv_mul_opNorm hM]

/-- **Constant-metric strong contraction**:
if `M.PosDef`, `0 ≤ β < 1`, `‖M^{1/2} J_t M^{-1/2}‖ ≤ Real.exp lam` for `0 < t.val`, and
`Real.exp lam ≤ β / (2 + β)`, then `0 < β`, `Real.exp lam < 1 / 3`, `lam < -Real.log 3`,
`2 * Real.exp lam * ((1 - Real.exp lam ^ T) / (1 - Real.exp lam)) ≤ β`, and DEER converges
globally at linear rate `β` in the `M`-weighted trajectory norm (`metricTrajNorm M`) with Euclidean
overshoot at most `Real.sqrt M.l2CondNumber`. -/
theorem deer_converges_constant_metric
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.PosDef)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {lam β : ℝ} (hβ_nn : 0 ≤ β) (hβ₁ : β < 1)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖CFC.sqrt M * stepJacobian f t (prevState 0 s t) * (CFC.sqrt M)⁻¹‖ ≤ Real.exp lam)
    (hlam : Real.exp lam ≤ β / (2 + β)) :
    0 < β ∧ Real.exp lam < 1 / 3 ∧ lam < -Real.log 3 ∧
      2 * Real.exp lam * ((1 - Real.exp lam ^ T) / (1 - Real.exp lam)) ≤ β ∧
      ∀ (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ),
        metricTrajNorm M (deerIter f s₀ sInit i - trueTrajectory f s₀) ≤
            β ^ i * metricTrajNorm M (sInit - trueTrajectory f s₀) ∧
          ‖deerIter f s₀ sInit i - trueTrajectory f s₀‖ ≤
            Real.sqrt M.l2CondNumber * β ^ i * ‖sInit - trueTrajectory f s₀‖ := by
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have h2β_pos : 0 < 2 + β := by linarith
  have hβ₀ : 0 < β := lt_of_le_of_ne hβ_nn fun h0 ↦ by
    rw [← h0, zero_div] at hlam; linarith
  have hfrac_lt : β / (2 + β) < 1 / 3 := by rw [div_lt_div_iff₀ h2β_pos (by norm_num)]; linarith
  have hexp_lt_third : Real.exp lam < 1 / 3 := hlam.trans_lt hfrac_lt
  have hexp_lt_one : Real.exp lam < 1 := hexp_lt_third.trans (by norm_num)
  have hlam_lt : lam < -Real.log 3 := by
    have hlog := Real.log_lt_log hexp_pos hexp_lt_third
    rwa [Real.log_exp, one_div, Real.log_inv] at hlog
  have hden_pos : 0 < 1 - Real.exp lam := sub_pos.mpr hexp_lt_one
  have hrate_frac : 2 * Real.exp lam / (1 - Real.exp lam) ≤ β := by
    rw [div_le_iff₀ hden_pos]
    have hmul : (2 + β) * Real.exp lam ≤ β := by
      have := mul_le_mul_of_nonneg_left hlam h2β_pos.le
      rwa [mul_div_cancel₀ _ h2β_pos.ne'] at this
    linarith
  have hgeom_eq : ∑ j ∈ Finset.range T, Real.exp lam ^ j =
      (1 - Real.exp lam ^ T) / (1 - Real.exp lam) := by
    rw [geom_sum_eq hexp_lt_one.ne T]
    have h1 : Real.exp lam - 1 = -(1 - Real.exp lam) := by ring
    have h2 : Real.exp lam ^ T - 1 = -(1 - Real.exp lam ^ T) := by ring
    rw [h1, h2, neg_div_neg_eq]
  have hgeom_le : 2 * Real.exp lam * ((1 - Real.exp lam ^ T) / (1 - Real.exp lam)) ≤ β := by
    rw [show 2 * Real.exp lam * ((1 - Real.exp lam ^ T) / (1 - Real.exp lam)) =
      (2 * Real.exp lam / (1 - Real.exp lam)) * (1 - Real.exp lam ^ T) by ring]
    exact (mul_le_mul hrate_frac (sub_le_self 1 (pow_nonneg hexp_pos.le T))
      (sub_nonneg.mpr (pow_le_one₀ hexp_pos.le hexp_lt_one.le)) hβ₀.le).trans_eq (mul_one β)
  have hcond_le : 2 * (Real.exp lam ^ 1) * (∑ j ∈ Finset.range T, Real.exp lam ^ j) ≤ β := by
    rwa [pow_one, hgeom_eq]
  set S : Matrix (Fin D) (Fin D) ℝ := CFC.sqrt M
  have hS_unit : IsUnit S := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hS_det : S.det ≠ 0 := (S.isUnit_iff_isUnit_det.mp hS_unit).ne_zero
  have hS_unit_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  let Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) := Matrix.toEuclideanCLE S hS_det
  have hconj_eq : ∀ A : Matrix (Fin D) (Fin D) ℝ, ‖conjOpEquiv Φ A‖ = ‖S * A * S⁻¹‖ := fun A ↦ by
    have hop : conjOpEquiv Φ A = Matrix.toEuclideanCLM (𝕜 := ℝ) (S * A * S⁻¹) := by
      ext1 x
      dsimp only [Φ]
      rw [conjOpEquiv_apply, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply,
        toEuclideanCLE_symm_eq hS_unit hS_det x, Matrix.toEuclideanCLM_apply,
        ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc]
    rw [hop, Matrix.l2_opNorm_toEuclideanCLM]
  have hchain : ∀ (s : EuclideanSpace ℝ (Fin T × Fin D)) (t k : ℕ), k ≤ t → t < T →
      ‖conjOpEquiv Φ (chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k)‖ ≤
        Real.exp lam ^ k := fun s t k hkt htT ↦ by
    rw [hconj_eq]
    induction k generalizing t with
    | zero =>
      rw [chainProd_zero, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_unit_det, pow_zero]
      exact Matrix.l2_opNorm_one_le
    | succ k ih =>
      have ht_pos : 0 < t := by omega
      have hsub : S * chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t (k + 1) * S⁻¹ =
          (S * stepJacobian f ⟨t, htT⟩ (prevState 0 s ⟨t, htT⟩) * S⁻¹) *
            (S * chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) (t - 1) k * S⁻¹) := by
        rw [chainProd_succ, dite_eq_left_of_eq_true (eq_true htT)]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc S⁻¹ S, Matrix.nonsing_inv_mul S hS_unit_det, Matrix.one_mul]
      rw [hsub, pow_succ']
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hstep ⟨t, htT⟩ s ht_pos) (ih (t - 1) (by omega) (by omega))
          (norm_nonneg _) hexp_pos.le)
  refine ⟨hβ₀, hexp_lt_third, hlam_lt, hgeom_le, fun s₀ sInit i ↦ ?_⟩
  have hconv := deer_converges_contraction_of_equiv Φ f hf (fun k ↦ Real.exp lam ^ k) hβ₀.le hβ₁
    hchain hcond_le s₀ sInit i
  have hmt1 := metricTrajNorm_eq_trajNormEquiv_cfcSqrt hM hS_det
    (deerIter f s₀ sInit i - trueTrajectory f s₀)
  have hmt2 := metricTrajNorm_eq_trajNormEquiv_cfcSqrt hM hS_det (sInit - trueTrajectory f s₀)
  have hcondM := toEuclideanCLE_cfcSqrt_symm_norm hM hS_det
  refine ⟨?_, ?_⟩
  · rw [hmt1, hmt2]; exact hconv.1
  · rw [← hcondM]; exact hconv.2.1

end StrongContractionGeneralNorm

/-! ### Section 2: Size of DEER Basin of Quadratic Convergence (Theorem 4 & Appendix H) -/

noncomputable section ResidualShrinkageAndQuadraticBasin

variable {T D : ℕ}

private lemma continuous_residual (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t)) (s₀ : EuclideanSpace ℝ (Fin D)) :
    Continuous (residual f s₀) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasFDerivAt_residual f s₀ s fun t ↦ (hf t).differentiable one_ne_zero _).continuousAt

private lemma residual_deerStep_eq_avg_sub_jac_mulVec
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s' : EuclideanSpace ℝ (Fin T × Fin D)) :
    let Δs := deerStep f s₀ s' - s'
    residual f s₀ (deerStep f s₀ s') =
      (∫ τ in (0 : ℝ)..1, residualJacobian f (s' + τ • Δs) - residualJacobian f s').toEuclideanLin
        Δs := by
  intro Δs
  have hftc := residual_sub_eq_avgJacobian_mulVec f hf s₀ (deerStep f s₀ s') s'
  have hΔ_eq : deerStep f s₀ s' - s' = Δs := rfl
  rw [hΔ_eq] at hftc
  have hJΔ : (residualJacobian f s').toEuclideanLin Δs = -residual f s₀ s' := by
    have hdet := (residualJacobian f s').isUnit_iff_isUnit_det.mp (isUnit_residualJacobian f s')
    rw [show Δs = -((residualJacobian f s')⁻¹.toEuclideanLin (residual f s₀ s')) by
      simp [Δs, deerStep_def], map_neg, ← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ hdet]
    exact congrArg Neg.neg (WithLp.ofLp_injective 2 (by simp))
  have hsub_lin : (avgJacobian f s' (deerStep f s₀ s') - residualJacobian f s').toEuclideanLin Δs =
      (avgJacobian f s' (deerStep f s₀ s')).toEuclideanLin Δs -
        (residualJacobian f s').toEuclideanLin Δs := by
    apply WithLp.ofLp_injective 2
    change ((avgJacobian f s' (deerStep f s₀ s') - residualJacobian f s') *ᵥ Δs.ofLp) =
      (avgJacobian f s' (deerStep f s₀ s') *ᵥ Δs.ofLp) - (residualJacobian f s' *ᵥ Δs.ofLp)
    exact Matrix.sub_mulVec _ _ _
  have hr : residual f s₀ (deerStep f s₀ s') =
      (avgJacobian f s' (deerStep f s₀ s') - residualJacobian f s').toEuclideanLin Δs := by
    rw [hsub_lin, hJΔ, sub_neg_eq_add]
    exact sub_eq_iff_eq_add.mp hftc
  have hJ_cont : Continuous (fun τ : ℝ ↦ residualJacobian f (s' + τ • Δs)) :=
    (continuous_residualJacobian f hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have havg : avgJacobian f s' (deerStep f s₀ s') - residualJacobian f s' =
      ∫ τ in (0 : ℝ)..1, residualJacobian f (s' + τ • Δs) - residualJacobian f s' := by
    rw [avgJacobian_def, hΔ_eq]
    conv_lhs =>
      arg 2
      rw [show residualJacobian f s' = ∫ _ in (0 : ℝ)..1, residualJacobian f s' by
        simp [intervalIntegral.integral_const]]
    exact (intervalIntegral.integral_sub (hJ_cont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)).symm
  rw [hr, havg]

private lemma intervalIntegral_id_zero_one : (∫ τ in (0 : ℝ)..1, τ) = 1 / 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ τ ^ 2 / 2) (f' := id)
    (fun τ _ ↦ by
      have hd := ((hasDerivAt_pow 2 τ).div_const (2 : ℝ)).congr_deriv (by ring)
      simpa only [id_eq] using hd)
    (continuous_id.intervalIntegrable 0 1)
  simpa using hftc

/-- **One-step Gauss--Newton residual quadratic shrinkage**:
if every `f t` is `C¹`, `0 ≤ L`, `residualJacobian f` is `L`-Lipschitz, and
`0 < μ ≤ (residualJacobian f s).minSingularValue ^ 2`, then
`‖residual f s₀ (deerStep f s₀ s)‖ ≤ (L / (2 * μ)) * ‖residual f s₀ s‖ ^ 2`. -/
theorem norm_residual_deerStep_le_of_lipschitz
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ)
    (hlip : ∀ s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D),
      ‖residualJacobian f s₁ - residualJacobian f s₂‖ ≤ L * ‖s₁ - s₂‖)
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D))
    (hmin : μ ≤ (residualJacobian f s).minSingularValue ^ 2) :
    ‖residual f s₀ (deerStep f s₀ s)‖ ≤ (L / (2 * μ)) * ‖residual f s₀ s‖ ^ 2 := by
  have hTD : 0 < T ∧ 0 < D := by
    by_contra hnot
    have hEmpty : IsEmpty (Fin T × Fin D) := by
      rw [isEmpty_prod]
      by_cases hT : 0 < T
      · right; exact ⟨fun d ↦ by have := d.isLt; omega⟩
      · left; exact ⟨fun t ↦ by have := t.isLt; omega⟩
    rw [Matrix.minSingularValue_of_isEmpty, zero_pow two_ne_zero] at hmin; linarith
  let _ : Nonempty (Fin T × Fin D) := ⟨⟨⟨0, hTD.1⟩, ⟨0, hTD.2⟩⟩⟩
  let Δs : EuclideanSpace ℝ (Fin T × Fin D) := deerStep f s₀ s - s
  have hΔ_norm : ‖Δs‖ ≤ ‖(residualJacobian f s)⁻¹‖ * ‖residual f s₀ s‖ := by
    rw [show Δs = -((residualJacobian f s)⁻¹.toEuclideanLin (residual f s₀ s)) by
      simp [Δs, deerStep_def], norm_neg]
    exact Matrix.norm_toEuclideanLin_le _ _
  have hinv_sq : ‖(residualJacobian f s)⁻¹‖ ^ 2 ≤ μ⁻¹ := by
    have hunit := isUnit_residualJacobian f s
    rw [l2_opNorm_inv_eq_inv_minSingularValue hunit, inv_pow]
    exact inv_anti₀ hμ hmin
  have hmat_norm :
      ‖∫ τ in (0 : ℝ)..1, residualJacobian f (s + τ • Δs) - residualJacobian f s‖ ≤
        (L / 2) * ‖Δs‖ := by
    have hcont : Continuous (fun τ : ℝ ↦ residualJacobian f (s + τ • Δs) - residualJacobian f s) :=
      ((continuous_residualJacobian f hf).comp
        (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
    have hint1 : IntervalIntegrable
        (fun τ : ℝ ↦ ‖residualJacobian f (s + τ • Δs) - residualJacobian f s‖)
        MeasureTheory.volume 0 1 := hcont.norm.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (L * ‖Δs‖) * τ) MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hle_int := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1)
      (f := fun τ ↦ residualJacobian f (s + τ • Δs) - residualJacobian f s) zero_le_one
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun τ hτ ↦ by
      have h1 := hlip (s + τ • Δs) s
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1] at h1
      exact h1.trans_eq (by ring)
    have hτ_int : (∫ τ in (0 : ℝ)..1, (L * ‖Δs‖) * τ) = (L / 2) * ‖Δs‖ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_id_zero_one]; ring
    exact hle_int.trans (hmono.trans_eq hτ_int)
  rw [residual_deerStep_eq_avg_sub_jac_mulVec f hf s₀ s]
  calc ‖(∫ τ in (0 : ℝ)..1,
          residualJacobian f (s + τ • Δs) - residualJacobian f s).toEuclideanLin Δs‖
      ≤ ‖∫ τ in (0 : ℝ)..1, residualJacobian f (s + τ • Δs) - residualJacobian f s‖ * ‖Δs‖ :=
        Matrix.norm_toEuclideanLin_le _ _
    _ ≤ ((L / 2) * ‖Δs‖) * ‖Δs‖ := mul_le_mul_of_nonneg_right hmat_norm (norm_nonneg Δs)
    _ = (L / 2) * ‖Δs‖ ^ 2 := by ring
    _ ≤ (L / 2) * (‖(residualJacobian f s)⁻¹‖ * ‖residual f s₀ s‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2) (by positivity)
    _ = (L / 2) * ‖(residualJacobian f s)⁻¹‖ ^ 2 * ‖residual f s₀ s‖ ^ 2 := by ring
    _ ≤ (L / 2) * μ⁻¹ * ‖residual f s₀ s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sq (by positivity))
          (sq_nonneg _)
    _ = (L / (2 * μ)) * ‖residual f s₀ s‖ ^ 2 := by ring

/-- **Linear dynamics exact one-step convergence (`L = 0`)**:
when step Jacobians are state-independent (`0`-Lipschitz), every single DEER step lands on
`trueTrajectory f s₀` (`deerIter f s₀ sInit k = trueTrajectory f s₀` for all `k ≥ 1`). -/
theorem deer_linear_exact_one_step
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (hconst : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      stepJacobian f t u = stepJacobian f t v)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D))
    {k : ℕ} (hk : 1 ≤ k) :
    deerIter f s₀ sInit k = trueTrajectory f s₀ ∧
      residual f s₀ (deerIter f s₀ sInit k) = 0 := by
  have hstep_exact : ∀ s : EuclideanSpace ℝ (Fin T × Fin D),
      deerStep f s₀ s = trueTrajectory f s₀ := fun s ↦ by
    have hlip0 : ∀ s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D),
        ‖residualJacobian f s₁ - residualJacobian f s₂‖ ≤ 0 * ‖s₁ - s₂‖ := fun s₁ s₂ ↦ by
      refine (lipschitz_residualJacobian_of_lipschitz_stepJacobian f le_rfl (fun t ht u v ↦ ?_)
        s₁ s₂).trans_eq (rfl)
      rw [hconst t ht u v, sub_self, norm_zero, zero_mul]
    have hJ_const : ∀ s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D),
        residualJacobian f s₁ = residualJacobian f s₂ := fun s₁ s₂ ↦
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hlip0 s₁ s₂) (norm_nonneg _)))
    have hr0 : residual f s₀ (deerStep f s₀ s) = 0 := by
      rw [residual_deerStep_eq_avg_sub_jac_mulVec f hf s₀ s]
      simp_rw [fun τ ↦ hJ_const (s + τ • (deerStep f s₀ s - s)) s, sub_self]
      simp [intervalIntegral.integral_zero]
    exact (residual_eq_zero_iff f s₀ _).mp hr0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [deerIter_succ, hstep_exact]
  exact ⟨rfl, residual_trueTrajectory f s₀⟩

private lemma le_two_pow_add_mul (j m : ℕ) : (j + 1) * 2 ^ m ≤ 2 ^ (m + j) := by
  rw [Nat.add_comm m j, pow_add]
  exact Nat.mul_le_mul_right (2 ^ m) Nat.lt_two_pow_self

private lemma quad_orbit_diff_bound
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hTD : 0 < T ∧ 0 < D) {L μ q : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (hmin : ∀ m : ℕ, μ ≤ (residualJacobian f (deerIter f s₀ sInit (i + m))).minSingularValue ^ 2)
    (hquad_decay : ∀ m : ℕ,
      ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ≤ (2 * μ / L) * q ^ (2 ^ m)) :
    ∀ m n : ℕ, ‖deerIter f s₀ sInit (i + (m + n)) - deerIter f s₀ sInit (i + m)‖ ≤
      (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ m) := by
  let _ : Nonempty (Fin T × Fin D) := ⟨⟨⟨0, hTD.1⟩, ⟨0, hTD.2⟩⟩⟩
  let x : ℕ → EuclideanSpace ℝ (Fin T × Fin D) := fun m ↦ deerIter f s₀ sInit (i + m)
  have hstep_dist : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ (2 * Real.sqrt μ / L) * q ^ (2 ^ k) := fun k ↦ by
    have hinv_bd : ‖(residualJacobian f (x k))⁻¹‖ ≤ (Real.sqrt μ)⁻¹ := by
      rw [l2_opNorm_inv_eq_inv_minSingularValue (isUnit_residualJacobian f (x k))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hμ)
        ((Real.sqrt_le_sqrt (hmin k)).trans_eq (Real.sqrt_sq (Matrix.minSingularValue_nonneg _)))
    have hdiff : x (k + 1) - x k =
        -((residualJacobian f (x k))⁻¹.toEuclideanLin (residual f s₀ (x k))) := by
      dsimp [x]; rw [← add_assoc, deerIter_succ, deerStep_def]; abel
    have hcoef : (Real.sqrt μ)⁻¹ * (2 * μ / L) = 2 * Real.sqrt μ / L := by
      have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      calc (Real.sqrt μ)⁻¹ * (2 * μ / L) = (Real.sqrt μ)⁻¹ * (2 * Real.sqrt μ ^ 2 / L) := by
            rw [Real.sq_sqrt hμ.le]
        _ = 2 * Real.sqrt μ / L := by field_simp
    calc ‖x (k + 1) - x k‖
        = ‖(residualJacobian f (x k))⁻¹.toEuclideanLin (residual f s₀ (x k))‖ := by
          rw [hdiff, norm_neg]
      _ ≤ ‖(residualJacobian f (x k))⁻¹‖ * ‖residual f s₀ (x k)‖ :=
          Matrix.norm_toEuclideanLin_le _ _
      _ ≤ (Real.sqrt μ)⁻¹ * ((2 * μ / L) * q ^ (2 ^ k)) :=
          mul_le_mul hinv_bd (hquad_decay k) (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg μ))
      _ = (2 * Real.sqrt μ / L) * q ^ (2 ^ k) := by rw [← mul_assoc, hcoef]
  have hdiff_sum : ∀ m n : ℕ,
      ‖x (m + n) - x m‖ ≤ (2 * Real.sqrt μ / L) * q ^ (2 ^ m) * ∑ j ∈ Finset.range n, q ^ j := by
    intro m n
    induction n with
    | zero => simp
    | succ n ih =>
      have hq_pow_le : q ^ (2 ^ m) ≤ q := by
        simpa only [pow_one] using pow_le_pow_of_le_one hq_nn hq_lt.le
          (Nat.one_le_two_pow : 1 ≤ 2 ^ m)
      have hpow_le : q ^ (2 ^ (m + n)) ≤ q ^ (2 ^ m) * q ^ n :=
        calc q ^ (2 ^ (m + n)) ≤ q ^ ((n + 1) * 2 ^ m) :=
              pow_le_pow_of_le_one hq_nn hq_lt.le (le_two_pow_add_mul n m)
          _ = q ^ (2 ^ m) * (q ^ (2 ^ m)) ^ n := by
              rw [add_mul, one_mul, pow_add, mul_comm n (2 ^ m), pow_mul, mul_comm]
          _ ≤ q ^ (2 ^ m) * q ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hq_nn _) hq_pow_le n)
                (pow_nonneg hq_nn _)
      rw [← add_assoc, show x (m + n + 1) - x m = (x (m + n + 1) - x (m + n)) + (x (m + n) - x m) by
        abel]
      refine (norm_add_le _ _).trans ?_
      rw [Finset.sum_range_succ, mul_add, add_comm]
      refine add_le_add ih ?_
      have hstep' := hstep_dist (m + n)
      have hmul' := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 2 * Real.sqrt μ / L)
      exact hstep'.trans (hmul'.trans_eq (by ring))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  intro m n
  have hgeom : ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt.ne n]
    have h1 : q - 1 = -(1 - q) := by ring
    have h2 : q ^ n - 1 = -(1 - q ^ n) := by ring
    rw [h1, h2, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_nn n)) h1q_pos.le
  calc ‖x (m + n) - x m‖
      ≤ (2 * Real.sqrt μ / L) * q ^ (2 ^ m) * ∑ j ∈ Finset.range n, q ^ j := hdiff_sum m n
    _ ≤ (2 * Real.sqrt μ / L) * q ^ (2 ^ m) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ m) := by field_simp

private lemma quad_orbit_cauchySeq
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    {L μ q : ℝ} (hL : 0 < L) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (hdiff_bound : ∀ m n : ℕ, ‖deerIter f s₀ sInit (i + (m + n)) - deerIter f s₀ sInit (i + m)‖ ≤
      (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ m)) :
    CauchySeq (fun m : ℕ ↦ deerIter f s₀ sInit (i + m)) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend0 : Filter.Tendsto (fun m : ℕ ↦ (2 * Real.sqrt μ / (L * (1 - q))) * q ^ m)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) (ε / 2) (half_pos hε)
  refine ⟨N, fun a ha b hb ↦ ?_⟩
  have ha' : ‖deerIter f s₀ sInit (i + a) - deerIter f s₀ sInit (i + N)‖ ≤
      (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ N) := by
    have h := hdiff_bound N (a - N)
    rwa [Nat.add_sub_cancel' ha] at h
  have hb' : ‖deerIter f s₀ sInit (i + b) - deerIter f s₀ sInit (i + N)‖ ≤
      (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ N) := by
    have h := hdiff_bound N (b - N)
    rwa [Nat.add_sub_cancel' hb] at h
  have hqpow : q ^ (2 ^ N) ≤ q ^ N :=
    pow_le_pow_of_le_one hq_nn hq_lt.le Nat.lt_two_pow_self.le
  have hC_nn : 0 ≤ (2 * Real.sqrt μ / (L * (1 - q))) * q ^ N :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (mul_nonneg hL.le h1q_pos.le)) (pow_nonneg hq_nn N)
  have hN_eps : (2 * Real.sqrt μ / (L * (1 - q))) * q ^ N < ε / 2 := by
    have hN' := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hC_nn] at hN'
  have hbdN : (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ N) < ε / 2 :=
    (mul_le_mul_of_nonneg_left hqpow (by positivity)).trans_lt hN_eps
  rw [dist_eq_norm, show deerIter f s₀ sInit (i + a) - deerIter f s₀ sInit (i + b) =
    (deerIter f s₀ sInit (i + a) - deerIter f s₀ sInit (i + N)) -
      (deerIter f s₀ sInit (i + b) - deerIter f s₀ sInit (i + N)) by abel]
  exact (norm_sub_le _ _).trans_lt (by linarith)

private lemma quad_orbit_cauchy_and_limit
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (hTD : 0 < T ∧ 0 < D) {L μ q : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (hmin : ∀ m : ℕ, μ ≤ (residualJacobian f (deerIter f s₀ sInit (i + m))).minSingularValue ^ 2)
    (hquad_decay : ∀ m : ℕ,
      ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ≤ (2 * μ / L) * q ^ (2 ^ m)) :
    Filter.Tendsto (fun m : ℕ ↦ deerIter f s₀ sInit (i + m)) Filter.atTop
        (nhds (trueTrajectory f s₀)) ∧
      (∀ m : ℕ, ‖deerIter f s₀ sInit (i + m) - trueTrajectory f s₀‖ ≤
        (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ m)) := by
  have hdiff_bound := quad_orbit_diff_bound f hTD hL hμ hq_nn hq_lt s₀ sInit i hmin hquad_decay
  have hcauchy := quad_orbit_cauchySeq f hL hq_nn hq_lt s₀ sInit i hdiff_bound
  obtain ⟨sLim, hsLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hres_tend : Filter.Tendsto (fun m : ℕ ↦ residual f s₀ (deerIter f s₀ sInit (i + m)))
      Filter.atTop (nhds (residual f s₀ sLim)) :=
    ((continuous_residual f hf s₀).continuousAt.tendsto).comp hsLim
  have hres_zero : Filter.Tendsto (fun m : ℕ ↦ residual f s₀ (deerIter f s₀ sInit (i + m)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ (2 * μ / L) * q ^ m)
      (fun _ ↦ norm_nonneg _) (fun m ↦ (hquad_decay m).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq_nn hq_lt.le Nat.lt_two_pow_self.le) (by positivity)
    · simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt)
  have hsLim_eq : sLim = trueTrajectory f s₀ :=
    (residual_eq_zero_iff f s₀ sLim).mp (tendsto_nhds_unique hres_tend hres_zero)
  rw [hsLim_eq] at hsLim
  refine ⟨hsLim, fun m ↦ ?_⟩
  have htend := ((hsLim.comp (Filter.tendsto_add_atTop_nat m)).sub
    (tendsto_const_nhds (x := deerIter f s₀ sInit (i + m)))).norm
  rw [norm_sub_rev]
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  simpa only [Function.comp_apply, Nat.add_comm n m] using hdiff_bound m n

/-- Predicate packaging quadratic basin convergence from DEER iteration `i` onwards with
contraction parameter `q := (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit i)‖ < 1`:
basin invariance (`‖r‖ < 2μ/L`), stepwise quadratic shrinkage, doubly exponential residual and
trajectory-error decay, and convergence to `trueTrajectory f s₀`. -/
def IsQuadraticallyConvergentFrom
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D))
    (i : ℕ) (L μ : ℝ) : Prop :=
  let q : ℝ := (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit i)‖
  0 ≤ q ∧ q < 1 ∧
    (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ < 2 * μ / L) ∧
    (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m + 1))‖ ≤
      (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ^ 2) ∧
    (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ≤ (2 * μ / L) * q ^ (2 ^ m)) ∧
    Filter.Tendsto (fun m : ℕ ↦ deerIter f s₀ sInit (i + m)) Filter.atTop
      (nhds (trueTrajectory f s₀)) ∧
    (∀ m : ℕ, ‖deerIter f s₀ sInit (i + m) - trueTrajectory f s₀‖ ≤
      (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ m))

theorem isQuadraticallyConvergentFrom_def
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D))
    (i : ℕ) (L μ : ℝ) :
    IsQuadraticallyConvergentFrom f s₀ sInit i L μ ↔
      let q : ℝ := (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit i)‖
      0 ≤ q ∧ q < 1 ∧
        (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ < 2 * μ / L) ∧
        (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m + 1))‖ ≤
          (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ^ 2) ∧
        (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ≤ (2 * μ / L) * q ^ (2 ^ m)) ∧
        Filter.Tendsto (fun m : ℕ ↦ deerIter f s₀ sInit (i + m)) Filter.atTop
          (nhds (trueTrajectory f s₀)) ∧
        (∀ m : ℕ, ‖deerIter f s₀ sInit (i + m) - trueTrajectory f s₀‖ ≤
          (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ m)) := Iff.rfl

@[simp, grind =] theorem isQuadraticallyConvergentFrom_iff
    {f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {s₀ : EuclideanSpace ℝ (Fin D)} {sInit : EuclideanSpace ℝ (Fin T × Fin D)}
    {i : ℕ} {L μ : ℝ} :
    IsQuadraticallyConvergentFrom f s₀ sInit i L μ ↔
      let q : ℝ := (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit i)‖
      0 ≤ q ∧ q < 1 ∧
        (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ < 2 * μ / L) ∧
        (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m + 1))‖ ≤
          (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ^ 2) ∧
        (∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ≤ (2 * μ / L) * q ^ (2 ^ m)) ∧
        Filter.Tendsto (fun m : ℕ ↦ deerIter f s₀ sInit (i + m)) Filter.atTop
          (nhds (trueTrajectory f s₀)) ∧
        (∀ m : ℕ, ‖deerIter f s₀ sInit (i + m) - trueTrajectory f s₀‖ ≤
          (2 * Real.sqrt μ / (L * (1 - q))) * q ^ (2 ^ m)) := Iff.rfl

/-- **Quadratic basin convergence theorem (general PL orbit form)**:
given `0 < L`, `L`-Lipschitz step Jacobians for `0 < t.val`, `0 < μ` lower-bounding
`σ_min(J(s^{(i + m)})) ^ 2` for all `m : ℕ`, and `‖r(s^{(i)})‖ < 2 * μ / L`, every iterate
`s^{(i + m)}` remains in the `< 2 * μ / L` basin, satisfies stepwise quadratic shrinkage
`‖r(s^{(i+m+1)})‖ ≤ (L / (2 * μ)) * ‖r(s^{(i+m)})‖ ^ 2`, decays doubly exponentially in both
residual and trajectory error `‖s^{(i+m)} - trueTrajectory f s₀‖`, and converges to
`trueTrajectory f s₀`. -/
theorem deer_quadratic_basin_of_plBound
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (hmin : ∀ m : ℕ, μ ≤ (residualJacobian f (deerIter f s₀ sInit (i + m))).minSingularValue ^ 2)
    (hbasin : ‖residual f s₀ (deerIter f s₀ sInit i)‖ < 2 * μ / L) :
    IsQuadraticallyConvergentFrom f s₀ sInit i L μ := by
  rw [isQuadraticallyConvergentFrom_iff]
  intro q
  have hTD : 0 < T ∧ 0 < D := by
    by_contra hnot
    have hEmpty : IsEmpty (Fin T × Fin D) := by
      rw [isEmpty_prod]
      by_cases hT : 0 < T
      · right; exact ⟨fun d ↦ by have := d.isLt; omega⟩
      · left; exact ⟨fun t ↦ by have := t.isLt; omega⟩
    have h0 := hmin 0
    rw [Matrix.minSingularValue_of_isEmpty, zero_pow two_ne_zero] at h0; linarith
  have h2μL_pos : 0 < 2 * μ / L := by positivity
  have hc_pos : 0 < L / (2 * μ) := by positivity
  have hq_nn : 0 ≤ q := mul_nonneg hc_pos.le (norm_nonneg _)
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [show (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit i)‖ =
      ‖residual f s₀ (deerIter f s₀ sInit i)‖ / (2 * μ / L) by field_simp]
    exact (div_lt_one h2μL_pos).mpr hbasin
  have hlip_J := lipschitz_residualJacobian_of_lipschitz_stepJacobian f hL.le hlip
  have hshrink : ∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m + 1))‖ ≤
      (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ^ 2 := fun m ↦ by
    rw [deerIter_succ]
    exact norm_residual_deerStep_le_of_lipschitz f hf hL.le hμ hlip_J s₀ _ (hmin m)
  have hquad_decay : ∀ m : ℕ,
      ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ≤ (2 * μ / L) * q ^ (2 ^ m) := fun m ↦ by
    suffices hscaled :
        (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ≤ q ^ (2 ^ m) by
      calc ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖
          = (2 * μ / L) * ((L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖) := by
            field_simp
        _ ≤ (2 * μ / L) * q ^ (2 ^ m) := mul_le_mul_of_nonneg_left hscaled h2μL_pos.le
    induction m with
    | zero => simp [q]
    | succ m ih =>
      calc (L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + (m + 1)))‖
          ≤ (L / (2 * μ)) * ((L / (2 * μ)) *
              ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ ^ 2) := by
            rw [← add_assoc]; exact mul_le_mul_of_nonneg_left (hshrink m) hc_pos.le
        _ = ((L / (2 * μ)) * ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖) ^ 2 := by ring
        _ ≤ (q ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
        _ = q ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]
  have hinv_basin : ∀ m : ℕ, ‖residual f s₀ (deerIter f s₀ sInit (i + m))‖ < 2 * μ / L := fun m ↦
    (hquad_decay m).trans_lt (mul_lt_of_lt_one_right h2μL_pos
      (pow_lt_one₀ hq_nn hq_lt (Nat.ne_of_gt (pow_pos zero_lt_two m))))
  obtain ⟨htend, herr⟩ := quad_orbit_cauchy_and_limit f hf hTD hL hμ hq_nn hq_lt s₀ sInit i
    hmin hquad_decay
  exact ⟨hq_nn, hq_lt, hinv_basin, hshrink, hquad_decay, htend, herr⟩

/-- **Quadratic basin convergence theorem (`meritPLConst` form on any invariant set `S`)**:
if `0 < L`, step Jacobians are `L`-Lipschitz, `0 < μ := meritPLConst f S`, every iterate
`deerIter f s₀ sInit (i + m)` lies in `S`, and
`‖residual f s₀ (deerIter f s₀ sInit i)‖ < 2 * μ / L`, then DEER converges quadratically from
iteration `i` onwards. -/
theorem deer_quadratic_basin_of_meritPLConst
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (hμ : 0 < meritPLConst f S)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (horb : ∀ m : ℕ, deerIter f s₀ sInit (i + m) ∈ S)
    (hbasin : ‖residual f s₀ (deerIter f s₀ sInit i)‖ < 2 * meritPLConst f S / L) :
    IsQuadraticallyConvergentFrom f s₀ sInit i L (meritPLConst f S) := by
  have hS_bdd : BddBelow { (residualJacobian f s).minSingularValue ^ 2 | s ∈ S } :=
    ⟨0, by rintro _ ⟨s, -, rfl⟩; positivity⟩
  refine deer_quadratic_basin_of_plBound f hf hL hμ hlip s₀ sInit i (fun m ↦ ?_) hbasin
  rw [meritPLConst_def]
  exact csInf_le hS_bdd ⟨deerIter f s₀ sInit (i + m), horb m, rfl⟩

/-- **Half-radius quadratic basin corollary (`≤ μ / L`)**:
any iterate satisfying the smaller threshold `‖r(s^{(i)})‖ ≤ μ / L` lies strictly inside the
`< 2 * μ / L` quadratic convergence basin. -/
theorem deer_quadratic_basin_of_meritPLConst_half
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (hμ : 0 < meritPLConst f S)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (horb : ∀ m : ℕ, deerIter f s₀ sInit (i + m) ∈ S)
    (hbasin : ‖residual f s₀ (deerIter f s₀ sInit i)‖ ≤ meritPLConst f S / L) :
    IsQuadraticallyConvergentFrom f s₀ sInit i L (meritPLConst f S) :=
  deer_quadratic_basin_of_meritPLConst f hf S hL hlip hμ s₀ sInit i horb
    (hbasin.trans_lt (by rw [mul_div_assoc]; exact lt_two_mul_self (div_pos hμ hL)))

/-- **LLE-parameterized quadratic basin (`lam ≠ 0`)**:
under `0 < T`, `0 < D`, `C¹` dynamics with `L`-Lipschitz step Jacobians (`0 < L`), and
`HasLLERegularity f a b lam` (`lam ≠ 0`), any iterate satisfying
`‖r(s^{(i)})‖ < (2 / (a ^ 2 * L)) * ((exp lam - 1) / (exp (lam * T) - 1)) ^ 2`
lies inside the quadratic convergence basin. -/
theorem deer_quadratic_basin_of_lleRegularity
    (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {a b lam L : ℝ} (hlam : lam ≠ 0) (hlle : HasLLERegularity f a b lam)
    (hL : 0 < L)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (hbasin : ‖residual f s₀ (deerIter f s₀ sInit i)‖ <
      (2 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2) :
    let μ := meritPLConst f Set.univ
    0 < μ ∧ (2 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2 ≤ 2 * μ / L ∧
      IsQuadraticallyConvergentFrom f s₀ sInit i L μ := by
  obtain ⟨ha, -, -, -⟩ := (hasLLERegularity_iff.mp hlle)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hthm1 :=
    sqrt_meritPLConst_bounds_of_lleRegularity f Set.univ hT hD Set.univ_nonempty hlam hlle
  have hμ : 0 < meritPLConst f Set.univ := hthm1.1
  have hlower : (1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ≤
      Real.sqrt (meritPLConst f Set.univ) := hthm1.2.1
  have hterm_nn : 0 ≤ (1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) := by
    have hne : Real.exp lam ≠ 1 := by rw [← Real.exp_zero]; exact Real.exp_injective.ne hlam
    have hpos_sum : 0 < (Real.exp (lam * T) - 1) / (Real.exp lam - 1) := by
      rw [← show ∑ j ∈ Finset.range T, Real.exp lam ^ j =
          (Real.exp (lam * T) - 1) / (Real.exp lam - 1) by
        rw [geom_sum_eq hne T, ← Real.exp_nat_mul, mul_comm (T : ℝ) lam]]
      exact Finset.sum_pos (fun j _ ↦ pow_pos (Real.exp_pos lam) j) ⟨0, Finset.mem_range.mpr hT⟩
    exact mul_nonneg (one_div_nonneg.mpr ha_pos.le)
      (by rw [← inv_div]; exact inv_nonneg.mpr hpos_sum.le)
  have hsq_le : ((1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1))) ^ 2 ≤
      meritPLConst f Set.univ := by
    simpa only [Real.sq_sqrt hμ.le] using pow_le_pow_left₀ hterm_nn hlower 2
  have hrad_le : (2 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2 ≤
      2 * meritPLConst f Set.univ / L := by
    have hmul := mul_le_mul_of_nonneg_left hsq_le (div_nonneg zero_le_two hL.le)
    rwa [show (2 / L) * ((1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1))) ^ 2 =
      (2 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2 by ring,
      show (2 / L) * meritPLConst f Set.univ = 2 * meritPLConst f Set.univ / L by ring] at hmul
  exact ⟨hμ, hrad_le, deer_quadratic_basin_of_meritPLConst f hf Set.univ hL hlip hμ s₀ sInit i
    (fun _ ↦ Set.mem_univ _) (hbasin.trans_le hrad_le)⟩

/-- **LLE-parameterized quadratic basin (`lam = 0`)**:
under `0 < T`, `0 < D`, `C¹` dynamics with `L`-Lipschitz step Jacobians (`0 < L`), and
`HasLLERegularity f a b 0`, any iterate satisfying
`‖r(s^{(i)})‖ < 2 / (a ^ 2 * L * T ^ 2)` lies inside the quadratic convergence basin. -/
theorem deer_quadratic_basin_of_lleRegularity_zero
    (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {a b L : ℝ} (hlle : HasLLERegularity f a b 0) (hL : 0 < L)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (hbasin : ‖residual f s₀ (deerIter f s₀ sInit i)‖ < 2 / (a ^ 2 * L * (T : ℝ) ^ 2)) :
    let μ := meritPLConst f Set.univ
    0 < μ ∧ 2 / (a ^ 2 * L * (T : ℝ) ^ 2) ≤ 2 * μ / L ∧
      IsQuadraticallyConvergentFrom f s₀ sInit i L μ := by
  obtain ⟨ha, -, -, -⟩ := (hasLLERegularity_iff.mp hlle)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hthm1 :=
    sqrt_meritPLConst_bounds_of_lleRegularity_zero f Set.univ hT hD Set.univ_nonempty hlle
  have hμ : 0 < meritPLConst f Set.univ := hthm1.1
  have hsq_le : (1 / (a * (T : ℝ))) ^ 2 ≤ meritPLConst f Set.univ := by
    simpa only [Real.sq_sqrt hμ.le] using
      pow_le_pow_left₀ (one_div_nonneg.mpr (mul_pos ha_pos hT_pos).le) hthm1.2.1 2
  have hrad_le : 2 / (a ^ 2 * L * (T : ℝ) ^ 2) ≤ 2 * meritPLConst f Set.univ / L := by
    have hmul := mul_le_mul_of_nonneg_left hsq_le (div_nonneg zero_le_two hL.le)
    rwa [show (2 / L) * (1 / (a * (T : ℝ))) ^ 2 = 2 / (a ^ 2 * L * (T : ℝ) ^ 2) by ring,
      show (2 / L) * meritPLConst f Set.univ = 2 * meritPLConst f Set.univ / L by ring] at hmul
  exact ⟨hμ, hrad_le, deer_quadratic_basin_of_meritPLConst f hf Set.univ hL hlip hμ s₀ sInit i
    (fun _ ↦ Set.mem_univ _) (hbasin.trans_le hrad_le)⟩

/-- **LLE-parameterized half-radius corollary**:
the weaker condition `‖r(s^{(i)})‖ ≤ (1 / (a ^ 2 * L)) * ((exp lam - 1) / (exp (lam * T) - 1)) ^ 2`
implies `‖r(s^{(i)})‖ < (2 / (a ^ 2 * L)) * ((exp lam - 1) / (exp (lam * T) - 1)) ^ 2` and hence
quadratic convergence. -/
theorem deer_quadratic_basin_of_lleRegularity_half
    (hT : 0 < T) (hD : 0 < D)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {a b lam L : ℝ} (hlam : lam ≠ 0) (hlle : HasLLERegularity f a b lam)
    (hL : 0 < L)
    (hlip : ∀ t : Fin T, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin D),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ)
    (hbasin : ‖residual f s₀ (deerIter f s₀ sInit i)‖ ≤
      (1 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2) :
    0 < meritPLConst f Set.univ ∧
      IsQuadraticallyConvergentFrom f s₀ sInit i L (meritPLConst f Set.univ) := by
  obtain ⟨ha, -, -, -⟩ := (hasLLERegularity_iff.mp hlle)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hne1 : Real.exp lam - 1 ≠ 0 :=
    sub_ne_zero.mpr (by rw [← Real.exp_zero]; exact Real.exp_injective.ne hlam)
  have hneT : Real.exp (lam * T) - 1 ≠ 0 := sub_ne_zero.mpr (by
    rw [← Real.exp_zero]
    exact Real.exp_injective.ne (mul_ne_zero hlam (Nat.cast_pos.mpr hT).ne'))
  have hrad_pos : 0 < (1 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2 :=
    mul_pos (div_pos one_pos (mul_pos (sq_pos_of_pos ha_pos) hL))
      (sq_pos_iff.mpr (div_ne_zero hne1 hneT))
  have hlt : ‖residual f s₀ (deerIter f s₀ sInit i)‖ <
      (2 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2 := by
    refine hbasin.trans_lt ?_
    rw [show (2 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2 =
      2 * ((1 / (a ^ 2 * L)) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) ^ 2) by ring]
    exact lt_two_mul_self hrad_pos
  obtain ⟨hμ, -, hrest⟩ :=
    deer_quadratic_basin_of_lleRegularity hT hD f hf hlam hlle hL hlip s₀ sInit i hlt
  exact ⟨hμ, hrest⟩

end ResidualShrinkageAndQuadraticBasin

/-! ### Section 3: Step-Count Complexity and Repaired Logarithmic Bounds (Appendices F, K.1) -/

noncomputable section StepComplexityBounds

variable {T D : ℕ}

/-- **Doubly logarithmic step complexity inside the quadratic basin**:
for `0 < q < 1`, `0 < R`, and `0 < ε < R`, once
`Real.log (Real.log (R / ε) / Real.log (1 / q)) / Real.log 2 ≤ (m : ℝ)`, the doubly exponential
quadratic-basin decay satisfies `R * q ^ (2 ^ m) ≤ ε`. -/
theorem quadratic_steps_to_tol {R q ε : ℝ} (hR : 0 < R) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hε₀ : 0 < ε) (hεR : ε < R) (m : ℕ)
    (hm : Real.log (Real.log (R / ε) / Real.log (1 / q)) / Real.log 2 ≤ (m : ℝ)) :
    R * q ^ (2 ^ m) ≤ ε := by
  have h1q_gt : 1 < 1 / q := one_lt_one_div hq₀ hq₁
  have hlog_q_pos : 0 < Real.log (1 / q) := Real.log_pos h1q_gt
  have hlog_Rε_pos : 0 < Real.log (R / ε) := Real.log_pos ((one_lt_div hε₀).mpr hεR)
  have hK_pos : 0 < Real.log (R / ε) / Real.log (1 / q) := div_pos hlog_Rε_pos hlog_q_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_mul : Real.log (Real.log (R / ε) / Real.log (1 / q)) ≤ (m : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hm
  have hpow2 : Real.log (R / ε) / Real.log (1 / q) ≤ ((2 ^ m : ℕ) : ℝ) := by
    calc Real.log (R / ε) / Real.log (1 / q)
        = Real.exp (Real.log (Real.log (R / ε) / Real.log (1 / q))) := (Real.exp_log hK_pos).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hm_mul
      _ = ((2 ^ m : ℕ) : ℝ) := by
          push_cast; rw [← Real.log_pow, Real.exp_log (pow_pos zero_lt_two m)]
  have hpow_q_le : q ^ (2 ^ m) ≤ ε / R := by
    have hlog_le : Real.log (R / ε) ≤ ((2 ^ m : ℕ) : ℝ) * Real.log (1 / q) :=
      (div_le_iff₀ hlog_q_pos).mp hpow2
    have h1q_pow : R / ε ≤ (1 / q) ^ (2 ^ m) := by
      calc R / ε = Real.exp (Real.log (R / ε)) := (Real.exp_log (div_pos hR hε₀)).symm
        _ ≤ Real.exp (((2 ^ m : ℕ) : ℝ) * Real.log (1 / q)) := Real.exp_le_exp.mpr hlog_le
        _ = (1 / q) ^ (2 ^ m) := by
            rw [← Real.log_pow, Real.exp_log (pow_pos (div_pos one_pos hq₀) (2 ^ m))]
    rw [one_div, inv_pow] at h1q_pow
    rw [← inv_le_inv₀ (div_pos hε₀ hR) (pow_pos hq₀ (2 ^ m)), inv_div]
    exact h1q_pow
  exact (mul_le_mul_of_nonneg_left hpow_q_le hR.le).trans_eq (mul_div_cancel₀ ε hR.ne')

/-- Segment-averaged residual Jacobian operator norm bound: if
`‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ` for all `0 < t.val`, then
`‖avgJacobian f s₂ s₁‖ ≤ 1 + ρ`. -/
theorem norm_avgJacobian_le_one_add
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ)
    (s₂ s₁ : EuclideanSpace ℝ (Fin T × Fin D)) :
    ‖avgJacobian f s₂ s₁‖ ≤ 1 + ρ := by
  let G : Fin T → Matrix (Fin D) (Fin D) ℝ := fun t ↦
    ∫ τ in (0 : ℝ)..1, stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t)
  have havg_eq : avgJacobian f s₂ s₁ = jacMatrix G := by
    have h1 := residualJacobian_sub_avgJacobian_eq_subdiagMatrix f hf s₂ s₁
    have hsub_J : ∀ t : Fin T,
        (∫ τ in (0 : ℝ)..1, stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t) -
          stepJacobian f t (prevState 0 s₁ t)) =
        G t - stepJacobian f t (prevState 0 s₁ t) := fun t ↦ by
      rw [intervalIntegral.integral_sub
          ((continuous_stepJacobian_line f hf s₁ s₂ t).intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1)]
      simp [G, intervalIntegral.integral_const]
    have hjac_diff : residualJacobian f s₁ - jacMatrix G =
        subdiagMatrix (fun t ↦ G t - stepJacobian f t (prevState 0 s₁ t)) := by
      rw [residualJacobian_def, jacMatrix_sub]
    simp_rw [hsub_J] at h1
    rw [← hjac_diff] at h1
    exact sub_right_inj.mp h1
  have hG_bd : ∀ t : Fin T, 0 < t.val → ‖G t‖ ≤ ρ := fun t ht ↦ by
    have hnorm : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖stepJacobian f t (prevState 0 (s₂ + τ • (s₁ - s₂)) t)‖ ≤ ρ :=
      fun τ _ ↦ hstep t (s₂ + τ • (s₁ - s₂)) ht
    simpa only [G, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [havg_eq, jacMatrix_def]
  refine (norm_sub_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le ?_)
  rw [← pow_one (subdiagMatrix G)]
  refine l2_opNorm_subdiagMatrix_pow_le G 1 hρ fun t ht1 htT ↦ ?_
  rw [chainProd_one, dite_eq_left_of_eq_true (eq_true htT)]; exact hG_bd ⟨t, htT⟩ ht1

private lemma step_count_ceiling_of_res_le
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    {R β L μ : ℝ} (hR_nn : 0 ≤ R) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 0 < L) (hμ : 0 < μ)
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D))
    (hres : ∀ k : ℕ, ‖residual f s₀ (deerIter f s₀ sInit k)‖ ≤ R * β ^ k) :
    (∀ k : ℕ, (R = 0 ∨ Real.log (R * L / (2 * μ)) / Real.log (1 / β) < (k : ℝ)) →
      ‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L) ∧
      ∃ k : ℕ, (k : ℝ) ≤ max 0 (Real.log (R * L / (2 * μ)) / Real.log (1 / β)) + 1 ∧
        ‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L := by
  have hcheck : ∀ k : ℕ, (R = 0 ∨ Real.log (R * L / (2 * μ)) / Real.log (1 / β) < (k : ℝ)) →
      ‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L := fun k hk ↦ by
    by_cases hR0 : R = 0
    · refine (hres k).trans_lt ?_; rw [hR0, zero_mul]; positivity
    · have hlog_lt := hk.resolve_left hR0
      have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      have h1β_pos : 0 < 1 / β := div_pos one_pos hβ₀
      have h1β_gt : 1 < 1 / β := one_lt_one_div hβ₀ hβ₁
      have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos h1β_gt
      have hmul : Real.log (R * L / (2 * μ)) < (k : ℝ) * Real.log (1 / β) :=
        (div_lt_iff₀ hlogβ_pos).mp hlog_lt
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (by positivity), ← Real.log_rpow h1β_pos, Real.exp_log
        (Real.rpow_pos_of_pos h1β_pos _), Real.rpow_natCast, one_div, inv_pow,
        lt_inv_comm₀ (by positivity) (pow_pos hβ₀ k)] at hexp
      have hlt : R * β ^ k < 2 * μ / L := by
        rw [div_eq_mul_inv]
        calc R * β ^ k < R * ((R * L / (2 * μ))⁻¹) := mul_lt_mul_of_pos_left hexp hR_pos
          _ = 2 * μ * L⁻¹ := by field_simp
      exact (hres k).trans_lt hlt
  let x : ℝ := max 0 (Real.log (R * L / (2 * μ)) / Real.log (1 / β))
  have hx_nn : 0 ≤ x := le_max_left 0 _
  let k : ℕ := Nat.floor x + 1
  refine ⟨hcheck, k, ?_, ?_⟩
  · dsimp only [k]; push_cast; linarith [Nat.floor_le hx_nn]
  · by_cases hR0 : R = 0
    · exact hcheck k (Or.inl hR0)
    · refine hcheck k (Or.inr ((le_max_right 0 _).trans_lt ?_))
      dsimp only [k]; push_cast; exact Nat.lt_floor_add_one x

/-- **Repaired basin-entry step-count bound (Euclidean metric)**:
if `0 < β < 1`, `‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam ≤ β / (2 + β)` (`0 < t.val`),
`0 < L`, and `0 < μ`, then setting `R := (1 + Real.exp lam) * ‖sInit - trueTrajectory f s₀‖`,
any iteration `k` satisfying `R = 0 ∨ Real.log (R * L / (2 * μ)) / Real.log (1 / β) < (k : ℝ)`
achieves `‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L` (and there exists such `k`
at most `max 0 (Real.log (R * L / (2 * μ)) / Real.log (1 / β)) + 1`). -/
theorem deer_steps_to_quadratic_basin_of_contraction
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {lam β L μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 0 < L) (hμ : 0 < μ)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam)
    (hlam : Real.exp lam ≤ β / (2 + β))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) :
    let R := (1 + Real.exp lam) * ‖sInit - trueTrajectory f s₀‖
    (∀ k : ℕ, (R = 0 ∨ Real.log (R * L / (2 * μ)) / Real.log (1 / β) < (k : ℝ)) →
      ‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L) ∧
      ∃ k : ℕ, (k : ℝ) ≤ max 0 (Real.log (R * L / (2 * μ)) / Real.log (1 / β)) + 1 ∧
        ‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L := by
  intro R
  have hlam_log : lam ≤ Real.log (β / (2 + β)) := by
    have hlog := Real.log_le_log (Real.exp_pos lam) hlam
    rwa [Real.log_exp] at hlog
  have hno_os := deer_converges_no_overshoot_of_le_log f hf hβ₀ hβ₁ hstep hlam_log
  refine step_count_ceiling_of_res_le f (by positivity) hβ₀ hβ₁ hL hμ s₀ sInit fun k ↦ ?_
  let s_k := deerIter f s₀ sInit k
  let sStar := trueTrajectory f s₀
  have hr_eq : residual f s₀ s_k = (avgJacobian f sStar s_k).toEuclideanLin (s_k - sStar) := by
    have hsub := residual_sub_eq_avgJacobian_mulVec f hf s₀ s_k sStar
    dsimp only [sStar] at hsub ⊢
    rwa [residual_trueTrajectory, sub_zero] at hsub
  calc ‖residual f s₀ s_k‖
      = ‖(avgJacobian f sStar s_k).toEuclideanLin (s_k - sStar)‖ := by rw [hr_eq]
    _ ≤ ‖avgJacobian f sStar s_k‖ * ‖s_k - sStar‖ := Matrix.norm_toEuclideanLin_le _ _
    _ ≤ (1 + Real.exp lam) * (β ^ k * ‖sInit - sStar‖) :=
        mul_le_mul (norm_avgJacobian_le_one_add f hf (Real.exp_pos lam).le hstep sStar s_k)
          (hno_os.2.2.2 s₀ sInit k) (norm_nonneg _) (by positivity)
    _ = R * β ^ k := by dsimp [R, sStar]; ring

/-- **Repaired basin-entry step-count bound in a constant SPD metric `M`**:
if `0 < β < 1`, `M.PosDef`, `‖M^{1/2} J_t M^{-1/2}‖ ≤ Real.exp lam ≤ β / (2 + β)`,
`0 < L`, and `0 < μ`, then with
`R := Real.sqrt M.l2CondNumber * (1 + Real.sqrt M.l2CondNumber * Real.exp lam) * ‖sInit - s*‖`,
any iteration `k` with `R = 0 ∨ Real.log (R * L / (2 * μ)) / Real.log (1 / β) < (k : ℝ)` achieves
`‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L`. -/
theorem deer_steps_to_quadratic_basin_of_constant_metric
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.PosDef)
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hf : ∀ t : Fin T, ContDiff ℝ 1 (f t))
    {lam β L μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 0 < L) (hμ : 0 < μ)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → ‖CFC.sqrt M * stepJacobian f t (prevState 0 s t) * (CFC.sqrt M)⁻¹‖ ≤ Real.exp lam)
    (hlam : Real.exp lam ≤ β / (2 + β))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) :
    let κ := Real.sqrt M.l2CondNumber
    let R := κ * (1 + κ * Real.exp lam) * ‖sInit - trueTrajectory f s₀‖
    (∀ k : ℕ, (R = 0 ∨ Real.log (R * L / (2 * μ)) / Real.log (1 / β) < (k : ℝ)) →
      ‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L) ∧
      ∃ k : ℕ, (k : ℝ) ≤ max 0 (Real.log (R * L / (2 * μ)) / Real.log (1 / β)) + 1 ∧
        ‖residual f s₀ (deerIter f s₀ sInit k)‖ < 2 * μ / L := by
  intro κ R
  have hconv := deer_converges_constant_metric M hM f hf hβ₀.le hβ₁ hstep hlam
  set S : Matrix (Fin D) (Fin D) ℝ := CFC.sqrt M
  have hS_unit_det : IsUnit S.det :=
    S.isUnit_iff_isUnit_det.mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  have hJ_euc : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)), 0 < t.val →
      ‖stepJacobian f t (prevState 0 s t)‖ ≤ κ * Real.exp lam := fun t s ht ↦ by
    have hsplit : stepJacobian f t (prevState 0 s t) =
        S⁻¹ * (S * stepJacobian f t (prevState 0 s t) * S⁻¹) * S := by
      calc stepJacobian f t (prevState 0 s t)
          = (S⁻¹ * S) * stepJacobian f t (prevState 0 s t) * (S⁻¹ * S) := by
            rw [Matrix.nonsing_inv_mul S hS_unit_det, Matrix.one_mul, Matrix.mul_one]
        _ = S⁻¹ * (S * stepJacobian f t (prevState 0 s t) * S⁻¹) * S := by
            simp only [Matrix.mul_assoc]
    rw [hsplit]
    calc ‖S⁻¹ * (S * stepJacobian f t (prevState 0 s t) * S⁻¹) * S‖
        ≤ ‖S⁻¹‖ * ‖S * stepJacobian f t (prevState 0 s t) * S⁻¹‖ * ‖S‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg S))
      _ = (‖S⁻¹‖ * ‖S‖) * ‖S * stepJacobian f t (prevState 0 s t) * S⁻¹‖ := by ring
      _ ≤ (‖S⁻¹‖ * ‖S‖) * Real.exp lam :=
          mul_le_mul_of_nonneg_left (hstep t s ht) (mul_nonneg (norm_nonneg S⁻¹) (norm_nonneg S))
      _ = κ * Real.exp lam := by rw [cfcSqrt_opNorm_inv_mul_opNorm hM]
  refine step_count_ceiling_of_res_le f (by positivity) hβ₀ hβ₁ hL hμ s₀ sInit fun k ↦ ?_
  let s_k := deerIter f s₀ sInit k
  let sStar := trueTrajectory f s₀
  have hr_eq : residual f s₀ s_k = (avgJacobian f sStar s_k).toEuclideanLin (s_k - sStar) := by
    have hsub := residual_sub_eq_avgJacobian_mulVec f hf s₀ s_k sStar
    dsimp only [sStar] at hsub ⊢
    rwa [residual_trueTrajectory, sub_zero] at hsub
  calc ‖residual f s₀ s_k‖
      = ‖(avgJacobian f sStar s_k).toEuclideanLin (s_k - sStar)‖ := by rw [hr_eq]
    _ ≤ ‖avgJacobian f sStar s_k‖ * ‖s_k - sStar‖ := Matrix.norm_toEuclideanLin_le _ _
    _ ≤ (1 + κ * Real.exp lam) * (κ * β ^ k * ‖sInit - sStar‖) :=
        mul_le_mul (norm_avgJacobian_le_one_add f hf (by positivity) hJ_euc sStar s_k)
          (hconv.2.2.2.2 s₀ sInit k).2 (norm_nonneg _) (by positivity)
    _ = R * β ^ k := by dsimp [R, sStar]; ring

/-- **Repaired two-phase step-count formula**:
for `0 < β < 1` and positive `χ, L, r₀, μ`, `χ * β ^ k * r₀ = μ / L` holds if and only if
`k = Real.log (χ * L * r₀ / μ) / Real.log (1 / β)` (equivalently
`-(1 / Real.log β) * Real.log (χ * L * r₀ / μ)`), and `χ * β ^ k * r₀ < 2 * μ / L` holds
whenever `Real.log (χ * L * r₀ / (2 * μ)) / Real.log (1 / β) < k`. -/
theorem two_phase_step_count_iff {χ β L r₀ μ k : ℝ} (hχ : 0 < χ) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hL : 0 < L) (hr₀ : 0 < r₀) (hμ : 0 < μ) :
    (χ * β ^ k * r₀ = μ / L ↔ k = Real.log (χ * L * r₀ / μ) / Real.log (1 / β)) ∧
      Real.log (χ * L * r₀ / μ) / Real.log (1 / β) =
        -(1 / Real.log β) * Real.log (χ * L * r₀ / μ) ∧
      (Real.log (χ * L * r₀ / (2 * μ)) / Real.log (1 / β) < k →
        χ * β ^ k * r₀ < 2 * μ / L) := by
  have hlogβ_neg : Real.log β < 0 := Real.log_neg hβ₀ hβ₁
  have hlog_inv : Real.log (1 / β) = -Real.log β := by rw [one_div, Real.log_inv]
  have hlog_inv_pos : 0 < Real.log (1 / β) := by linarith
  have heq_neg : Real.log (χ * L * r₀ / μ) / Real.log (1 / β) =
      -(1 / Real.log β) * Real.log (χ * L * r₀ / μ) := by
    rw [hlog_inv]; field_simp [hlogβ_neg.ne]
  have hiff : χ * β ^ k * r₀ = μ / L ↔ k = Real.log (χ * L * r₀ / μ) / Real.log (1 / β) := by
    have heq_rpow : χ * β ^ k * r₀ = μ / L ↔ β ^ k = μ / (χ * L * r₀) := by
      constructor <;> intro h
      · field_simp [hχ.ne', hr₀.ne', hL.ne'] at h ⊢; linarith
      · field_simp [hχ.ne', hr₀.ne', hL.ne'] at h ⊢; linarith
    have hmem1 : β ^ k ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hβ₀ k)
    have hmem2 : μ / (χ * L * r₀) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by positivity)
    rw [heq_rpow, ← Real.log_injOn_pos.eq_iff hmem1 hmem2,
      Real.log_rpow hβ₀, show μ / (χ * L * r₀) = (χ * L * r₀ / μ)⁻¹ by field_simp, Real.log_inv]
    constructor <;> intro h
    · rw [hlog_inv]; field_simp [hlogβ_neg.ne] at h ⊢; linarith
    · rw [h, hlog_inv]; field_simp [hlogβ_neg.ne]
  have hlt : Real.log (χ * L * r₀ / (2 * μ)) / Real.log (1 / β) < k →
      χ * β ^ k * r₀ < 2 * μ / L := fun hk ↦ by
    have hmul : Real.log (χ * L * r₀ / (2 * μ)) < k * Real.log (1 / β) :=
      (div_lt_iff₀ hlog_inv_pos).mp hk
    rw [hlog_inv, mul_neg, ← Real.log_rpow hβ₀] at hmul
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity), Real.exp_neg, Real.exp_log (Real.rpow_pos_of_pos hβ₀ k),
      lt_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hβ₀ k)] at hexp
    calc χ * β ^ k * r₀ = (χ * r₀) * β ^ k := by ring
      _ < (χ * r₀) * ((χ * L * r₀ / (2 * μ))⁻¹) := mul_lt_mul_of_pos_left hexp (mul_pos hχ hr₀)
      _ = 2 * μ / L := by field_simp
  exact ⟨hiff, heq_neg, hlt⟩

end StepComplexityBounds

end Papers.arxiv_2508_16817
