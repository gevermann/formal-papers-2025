module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Papers.arxiv_2512_18330.GradientEstimator

import TauCeti.Probability.Distributions.Gaussian.OddMoments
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Unbiasedness of the Zero-Order Gradient Estimator

This module formalizes the unbiasedness half of Lemma 1 and Appendix D
(`\label{app:details}`, `\eqref{eq:zeta1}`) of Tatiana Tatarenko and Lucas Wey Hacker,
*"Learning Generalized Nash Equilibria in Non-Monotone Games with Quadratic Costs"*
(`arXiv:2512.18330v1`), together with `L^p(noiseMeasure n d m)` integrability of the parity
components `mainXBlock`, `quadBiasXBlock`, `mainLamBlock`, and `quadBiasLamBlock`.

## Main declarations

- `Papers.arxiv_2512_18330.memLp_mainXBlock`,
  `Papers.arxiv_2512_18330.memLp_quadBiasXBlock`,
  `Papers.arxiv_2512_18330.memLp_mainLamBlock`,
  `Papers.arxiv_2512_18330.memLp_quadBiasLamBlock`,
  `Papers.arxiv_2512_18330.integrable_inner_of_memLp_two_noise`: `L^p` and inner-product
  integrability under `noiseMeasure n d m`.
- `Papers.arxiv_2512_18330.integral_gradEstXBlock`: unbiasedness of player `i`'s primal gradient
  estimator `gradEstXBlock` (`E[ζ_{x^i}] = ∇_{x^i} F(z)`).
- `Papers.arxiv_2512_18330.integral_gradEstLamBlock`: unbiasedness of player `i`'s dual gradient
  estimator `gradEstLamBlock` (`E[ζ_{λ^i}] = ∇_{λ^i} F(z)`).
- `Papers.arxiv_2512_18330.integral_gradEst`: unbiasedness of the full stacked zero-order
  gradient estimator `gradEst` (`E[gradEst Γ σ δ z w] = ∇ F(z)`).

## Source correspondence

Anchored to `main.tex`:

- `\label{lem:grEst}`, `\eqref{eq:zeta1}`, `\label{app:details}`:
  `Papers.arxiv_2512_18330.integral_gradEstXBlock`,
  `Papers.arxiv_2512_18330.integral_gradEstLamBlock`,
  `Papers.arxiv_2512_18330.integral_gradEst`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace WithLp Filter Topology
open scoped ENNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2512_18330

section PartIntegrability

variable {n d : ℕ} {m : Fin n → ℕ}

/-- For fixed `z`, `w ↦ mainXBlock Γ z w i` belongs to `L^p(noiseMeasure n d m)` for all `p ≠ ⊤`. -/
theorem memLp_mainXBlock (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (i : Fin n) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun w ↦ mainXBlock Γ z w i) p (noiseMeasure n d m) := by
  obtain ⟨C, _, hC⟩ := exists_norm_mainXBlock_le Γ i
  have hcont : Continuous (fun w ↦ mainXBlock Γ z w i) := by
    simp only [mainXBlock_def]
    have hS : Continuous (fun w : NoiseSpace n d m ↦
        ∑ j : Fin n,
          ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
            ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have h1 : Continuous (fun w : NoiseSpace n d m ↦
          ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ) :=
        continuous_const.inner continuous_snd
      have h2 : Continuous (fun w : NoiseSpace n d m ↦ ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ) := by
        have hsg : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ shiftGradVec Γ ξ j) := by
          simp only [shiftGradVec_def]
          exact ((Γ.Q j).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst).add
            ((Γ.A j)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
              ((dualBlockLM m j).continuous_of_finiteDimensional.comp continuous_snd))
        exact (hsg.comp continuous_fst).inner continuous_snd
      have h3 : Continuous (fun w : NoiseSpace n d m ↦ blockNormSq j w.2 - (d : ℝ)) := by
        have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq j η) := by
          simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
        exact (hbn.comp continuous_snd).sub continuous_const
      exact (h1.mul h2).mul h3
    have hD : Continuous (fun w : NoiseSpace n d m ↦
        ∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.inner continuous_snd
    have hξ : Continuous (fun w : NoiseSpace n d m ↦ playerBlock w.1.1 i) :=
      (playerBlockLM n d i).continuous_of_finiteDimensional.comp
        (continuous_fst.comp continuous_fst)
    have hη : Continuous (fun w : NoiseSpace n d m ↦ playerBlock w.2 i) :=
      (playerBlockLM n d i).continuous_of_finiteDimensional.comp continuous_snd
    exact (hS.smul hξ).add (hD.smul hη)
  rw [← memLp_norm_iff hcont.aestronglyMeasurable]
  exact memLp_of_norm_le_poly_noise (f := fun w ↦ ‖mainXBlock Γ z w i‖)
    (C := C * (1 + ‖z‖)) (k₁ := 2) (k₂ := 4)
    hcont.norm.aestronglyMeasurable
    (fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hC z w) hp

/-- `w ↦ quadBiasXBlock Γ w i` belongs to `L^p(noiseMeasure n d m)` for all `p ≠ ⊤`. -/
theorem memLp_quadBiasXBlock (Γ : QuadraticGNEGame n d m) (i : Fin n)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun w ↦ quadBiasXBlock Γ w i) p (noiseMeasure n d m) := by
  obtain ⟨C, _, hC⟩ := exists_norm_quadBiasXBlock_le Γ i
  have hcont : Continuous (fun w ↦ quadBiasXBlock Γ w i) := by
    simp only [quadBiasXBlock_def]
    have hS : Continuous (fun w : NoiseSpace n d m ↦
        (1 / 2 : ℝ) * ∑ j : Fin n,
          ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2 * (blockNormSq j w.2 - (d : ℝ))) := by
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
      have h2 : Continuous (fun w : NoiseSpace n d m ↦ ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2) := by
        have hsg : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ shiftGradVec Γ ξ j) := by
          simp only [shiftGradVec_def]
          exact ((Γ.Q j).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst).add
            ((Γ.A j)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
              ((dualBlockLM m j).continuous_of_finiteDimensional.comp continuous_snd))
        exact ((hsg.comp continuous_fst).inner continuous_snd).pow 2
      have h3 : Continuous (fun w : NoiseSpace n d m ↦ blockNormSq j w.2 - (d : ℝ)) := by
        have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq j η) := by
          simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
        exact (hbn.comp continuous_snd).sub continuous_const
      exact h2.mul h3
    have hξ : Continuous (fun w : NoiseSpace n d m ↦ playerBlock w.1.1 i) :=
      (playerBlockLM n d i).continuous_of_finiteDimensional.comp
        (continuous_fst.comp continuous_fst)
    exact hS.smul hξ
  rw [← memLp_norm_iff hcont.aestronglyMeasurable]
  exact memLp_of_norm_le_poly_noise (f := fun w ↦ ‖quadBiasXBlock Γ w i‖)
    (C := C) (k₁ := 3) (k₂ := 4)
    hcont.norm.aestronglyMeasurable
    (fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hC w) hp

/-- For fixed `z`, `w ↦ mainLamBlock Γ z w i` belongs to `L^p(noiseMeasure n d m)`
for all `p ≠ ⊤`. -/
theorem memLp_mainLamBlock (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (i : Fin n) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun w ↦ mainLamBlock Γ z w i) p (noiseMeasure n d m) := by
  obtain ⟨C, _, hC⟩ := exists_norm_mainLamBlock_le Γ i
  have hcont : Continuous (fun w ↦ mainLamBlock Γ z w i) := by
    simp only [mainLamBlock_def]
    have h1 : Continuous (fun w : NoiseSpace n d m ↦
        ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ) :=
      continuous_const.inner continuous_snd
    have h2 : Continuous (fun w : NoiseSpace n d m ↦ ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ) := by
      have hsg : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ shiftGradVec Γ ξ i) := by
        simp only [shiftGradVec_def]
        exact ((Γ.Q i).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst).add
          ((Γ.A i)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
            ((dualBlockLM m i).continuous_of_finiteDimensional.comp continuous_snd))
      exact (hsg.comp continuous_fst).inner continuous_snd
    have h3 : Continuous (fun w : NoiseSpace n d m ↦ blockNormSq i w.2 - (d : ℝ)) := by
      have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq i η) := by
        simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
      exact (hbn.comp continuous_snd).sub continuous_const
    have hd : Continuous (fun w : NoiseSpace n d m ↦ dualBlock w.1.2 i) :=
      (dualBlockLM m i).continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_fst)
    exact ((h1.mul h2).mul h3).smul hd
  rw [← memLp_norm_iff hcont.aestronglyMeasurable]
  exact memLp_of_norm_le_poly_noise (f := fun w ↦ ‖mainLamBlock Γ z w i‖)
    (C := C * (1 + ‖z‖)) (k₁ := 2) (k₂ := 4)
    hcont.norm.aestronglyMeasurable
    (fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hC z w) hp

/-- `w ↦ quadBiasLamBlock Γ w i` belongs to `L^p(noiseMeasure n d m)` for all `p ≠ ⊤`. -/
theorem memLp_quadBiasLamBlock (Γ : QuadraticGNEGame n d m) (i : Fin n)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun w ↦ quadBiasLamBlock Γ w i) p (noiseMeasure n d m) := by
  obtain ⟨C, _, hC⟩ := exists_norm_quadBiasLamBlock_le Γ i
  have hcont : Continuous (fun w ↦ quadBiasLamBlock Γ w i) := by
    simp only [quadBiasLamBlock_def]
    have h2 : Continuous (fun w : NoiseSpace n d m ↦ ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ ^ 2) := by
      have hsg : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ shiftGradVec Γ ξ i) := by
        simp only [shiftGradVec_def]
        exact ((Γ.Q i).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst).add
          ((Γ.A i)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
            ((dualBlockLM m i).continuous_of_finiteDimensional.comp continuous_snd))
      exact ((hsg.comp continuous_fst).inner continuous_snd).pow 2
    have h3 : Continuous (fun w : NoiseSpace n d m ↦ blockNormSq i w.2 - (d : ℝ)) := by
      have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq i η) := by
        simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
      exact (hbn.comp continuous_snd).sub continuous_const
    have hd : Continuous (fun w : NoiseSpace n d m ↦ dualBlock w.1.2 i) :=
      (dualBlockLM m i).continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_fst)
    exact (continuous_const.mul (h2.mul h3)).smul hd
  rw [← memLp_norm_iff hcont.aestronglyMeasurable]
  exact memLp_of_norm_le_poly_noise (f := fun w ↦ ‖quadBiasLamBlock Γ w i‖)
    (C := C) (k₁ := 3) (k₂ := 4)
    hcont.norm.aestronglyMeasurable
    (fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hC w) hp

/-- The pointwise real inner product of two `L^2(noiseMeasure n d m)` maps is integrable. -/
theorem integrable_inner_of_memLp_two_noise {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f g : NoiseSpace n d m → F}
    (hf : MemLp f 2 (noiseMeasure n d m)) (hg : MemLp g 2 (noiseMeasure n d m)) :
    Integrable (fun w ↦ ⟪f w, g w⟫_ℝ) (noiseMeasure n d m) := by
  have hprod : Integrable (fun w ↦ ‖f w‖ * ‖g w‖) (noiseMeasure n d m) :=
    memLp_one_iff_integrable.mp (MemLp.fun_mul hf.norm hg.norm)
  refine hprod.mono (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun w ↦ ?_)
  have hpos : 0 ≤ ‖f w‖ * ‖g w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖⟪f w, g w⟫_ℝ‖ = |⟪f w, g w⟫_ℝ| := Real.norm_eq_abs _
    _ ≤ ‖f w‖ * ‖g w‖ := abs_real_inner_le_norm _ _
    _ = ‖‖f w‖ * ‖g w‖‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hpos]

end PartIntegrability

/-! ### Unbiasedness of the Zero-Order Gradient Estimator -/

section Unbiasedness

variable {n d : ℕ} {m : Fin n → ℕ}

private lemma integral_prod_eq_zero_of_odd_stdGaussian
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} (hf : ∀ p, f (-p) = -f p) :
    ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) = 0 := by
  have hneg₁ : MeasurePreserving (MeasurableEquiv.neg E₁) (stdGaussian E₁) (stdGaussian E₁) :=
    ⟨(MeasurableEquiv.neg E₁).measurable,
      IsGaussian.map_neg_eq_self (stdGaussian E₁) integral_id_stdGaussian⟩
  have hneg₂ : MeasurePreserving (MeasurableEquiv.neg E₂) (stdGaussian E₂) (stdGaussian E₂) :=
    ⟨(MeasurableEquiv.neg E₂).measurable,
      IsGaussian.map_neg_eq_self (stdGaussian E₂) integral_id_stdGaussian⟩
  let e : E₁ × E₂ ≃ᵐ E₁ × E₂ := (MeasurableEquiv.neg E₁).prodCongr (MeasurableEquiv.neg E₂)
  have hmp : MeasurePreserving e
      ((stdGaussian E₁).prod (stdGaussian E₂)) ((stdGaussian E₁).prod (stdGaussian E₂)) :=
    hneg₁.prod hneg₂
  have heq : ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
      ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by
    calc
      ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
          ∫ p, f p ∂(((stdGaussian E₁).prod (stdGaussian E₂)).map e) :=
        (integral_map_equiv e f).symm
      _ = ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by rw [hmp.map_eq]
  have hfun : (fun p : E₁ × E₂ ↦ f (e p)) = fun p ↦ -f p := funext fun p ↦ hf p
  rw [hfun, integral_neg] at heq
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at heq
  exact (smul_eq_zero.1 heq).resolve_left two_ne_zero

private lemma integral_eta_mainXBlock (Γ : QuadraticGNEGame n d m)
    (z : PrimalDualSpace n d m) (ξ : ActionSpace n d × DualSpace m) (i : Fin n) :
    ∫ η, mainXBlock Γ z (ξ, η) i ∂(stdGaussian (ActionSpace n d)) =
      (2 * ∑ j : Fin n,
          ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j),
            blockProj j (shiftGradVec Γ ξ j)⟫_ℝ) • playerBlock ξ.1 i +
        ∑ j : Fin n, playerBlock (constraintGradVec Γ (primalPart z) j) i := by
  let μ := stdGaussian (ActionSpace n d)
  let c_j (j : Fin n) (η : ActionSpace n d) : ℝ :=
    ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), η⟫_ℝ *
      ⟪shiftGradVec Γ ξ j, η⟫_ℝ * (blockNormSq j η - (d : ℝ))
  have hc_int (j : Fin n) : Integrable (c_j j) μ := by
    have hcont : Continuous (c_j j) := by
      have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq j η) := by
        simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
      exact ((continuous_const.inner continuous_id).mul
        (continuous_const.inner continuous_id)).mul (hbn.sub continuous_const)
    refine integrable_of_norm_le_poly_stdGaussian
      (C := ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ *
        ‖shiftGradVec Γ ξ j‖ * (1 + (d : ℝ))) (k := 4)
      hcont.aestronglyMeasurable fun η ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), η⟫_ℝ| ≤
        ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * (1 + ‖η‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    have h2 : |⟪shiftGradVec Γ ξ j, η⟫_ℝ| ≤ ‖shiftGradVec Γ ξ j‖ * (1 + ‖η‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    have h3 : |blockNormSq j η - (d : ℝ)| ≤ (1 + (d : ℝ)) * (1 + ‖η‖) ^ 2 := by
      have hbn : blockNormSq j η ≤ ‖η‖ ^ 2 := by
        rw [blockNormSq_eq_norm_sq_blockProj]
        have hproj : ‖blockProj j η‖ ≤ ‖η‖ := by
          calc
            ‖blockProj j η‖ ≤ ‖blockProj (n := n) (d := d) j‖ * ‖η‖ :=
              (blockProj j).le_opNorm η
            _ ≤ 1 * ‖η‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg η)
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
              rw [one_mul]
              have hsq : ‖blockProj j u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
                rw [norm_sq_blockProj, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
                exact Finset.single_le_sum
                  (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (u (a, b))) (Finset.mem_univ j)
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
            _ = ‖η‖ := one_mul _
        exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
      have hle : |blockNormSq j η - (d : ℝ)| ≤ blockNormSq j η + (d : ℝ) := by
        rw [abs_le]; constructor <;> linarith [blockNormSq_nonneg j η]
      have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith [norm_nonneg η, sq_nonneg ‖η‖]
    have hmul := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
      (abs_nonneg _) (by positivity)
    linarith [show (‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * (1 + ‖η‖)) *
        (‖shiftGradVec Γ ξ j‖ * (1 + ‖η‖)) * ((1 + (d : ℝ)) * (1 + ‖η‖) ^ 2) =
        ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ *
          ‖shiftGradVec Γ ξ j‖ * (1 + (d : ℝ)) * (1 + ‖η‖) ^ 4 by ring]
  have hq_int (j : Fin n) :
      Integrable (fun η : ActionSpace n d ↦
        ⟪constraintGradVec Γ (primalPart z) j, η⟫_ℝ • playerBlock η i) μ := by
    have hlin_c : Continuous (fun η : ActionSpace n d ↦
        ⟪constraintGradVec Γ (primalPart z) j, η⟫_ℝ) :=
      continuous_const.inner continuous_id
    have hcont : Continuous (fun η : ActionSpace n d ↦
        ⟪constraintGradVec Γ (primalPart z) j, η⟫_ℝ • playerBlock η i) :=
      hlin_c.smul ((playerBlockLM n d i).continuous_of_finiteDimensional)
    refine integrable_of_norm_le_poly_stdGaussian
      (C := ‖constraintGradVec Γ (primalPart z) j‖) (k := 2)
      hcont.aestronglyMeasurable fun η ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |⟪constraintGradVec Γ (primalPart z) j, η⟫_ℝ| ≤
        ‖constraintGradVec Γ (primalPart z) j‖ * (1 + ‖η‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    have h2 : ‖playerBlock η i‖ ≤ 1 + ‖η‖ := by
      have hsq : ‖playerBlock η i‖ ^ 2 ≤ ‖η‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (η (a, b))) (Finset.mem_univ i)
      have hle : ‖playerBlock η i‖ ≤ ‖η‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    linarith [show ‖constraintGradVec Γ (primalPart z) j‖ * (1 + ‖η‖) * (1 + ‖η‖) =
      ‖constraintGradVec Γ (primalPart z) j‖ * (1 + ‖η‖) ^ 2 by ring]
  have hfun : (fun η : ActionSpace n d ↦ mainXBlock Γ z (ξ, η) i) =
      fun η ↦ (∑ j : Fin n, c_j j η) • playerBlock ξ.1 i +
        ∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, η⟫_ℝ • playerBlock η i := by
    ext η k
    simp only [mainXBlock_def, c_j, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
    congr 1
    change _ = (EuclideanSpace.proj (𝕜 := ℝ) k)
      (∑ j, ⟪constraintGradVec Γ (primalPart z) j, η⟫_ℝ • playerBlock η i)
    rw [map_sum]
    simp [smul_eq_mul]
  rw [hfun, integral_add ((integrable_finsetSum Finset.univ fun j _ ↦ hc_int j).smul_const _)
      (integrable_finsetSum Finset.univ fun j _ ↦ hq_int j),
    integral_smul_const, integral_finsetSum Finset.univ (fun j _ ↦ hc_int j),
    integral_finsetSum Finset.univ (fun j _ ↦ hq_int j)]
  congr 1
  · rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_inner_mul_inner_mul_blockNormSq_sub
      (Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j))
      (shiftGradVec Γ ξ j) j
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_inner_smul_block (constraintGradVec Γ (primalPart z) j) i

private lemma inner_gradLagrangian_blockProj_Q_eq (Γ : QuadraticGNEGame n d m)
    {j : Fin n} (hQ : (Γ.Q j).IsSymm) (z : PrimalDualSpace n d m) (ξx : ActionSpace n d) :
    ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j),
        blockProj j ((Γ.Q j).toEuclideanLin ξx)⟫_ℝ =
      ⟪(Γ.H j)ᵀ.toEuclideanLin
          (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j)), ξx⟫_ℝ := by
  let nj := Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)
  have h1 : ⟪nj, blockProj j ((Γ.Q j).toEuclideanLin ξx)⟫_ℝ =
      ⟪(Γ.Q j)ᵀ.toEuclideanLin (blockProj j nj), ξx⟫_ℝ := by
    have hself : ⟪blockProj j nj, (Γ.Q j).toEuclideanLin ξx⟫_ℝ =
        ⟪nj, blockProj j ((Γ.Q j).toEuclideanLin ξx)⟫_ℝ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (blockProj_selfAdjoint j)) nj ((Γ.Q j).toEuclideanLin ξx)
    have hct : (Γ.Q j)ᵀ = (Γ.Q j)ᴴ := by ext; simp
    rw [← hself, hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  rw [h1]
  congr 1
  ext ⟨k, a⟩
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fintype.sum_prod_type, blockProj_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsymm : Γ.Q j (j, b) (k, a) = Γ.Q j (k, a) (j, b) :=
      (hQ.apply (j, b) (k, a)).symm
    have hblk : nj (j, b) =
        Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j) b := by
      have hb := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v b)
        (Γ.playerBlock_gradLagrangian_eq hQ (primalPart z) (dualBlock (dualPart z) j))
      exact hb
    rw [QuadraticGNEGame.H_apply, hsymm, hblk]
    ring
  · intro l _ hlj
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hlj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Unbiasedness of player `i`'s primal gradient estimator:
for symmetric `Q_j` and any `σ ≠ 0, δ ≠ 0`, `E[ζ_{x^i}] = ∇_{x^i} F(z)`. -/
theorem integral_gradEstXBlock (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) (i : Fin n) :
    ∫ w, gradEstXBlock Γ σ δ z w i ∂(noiseMeasure n d m) =
      playerBlock (primalPart (Γ.gapGrad z)) i := by
  have hint_m : Integrable (fun w ↦ mainXBlock Γ z w i) (noiseMeasure n d m) :=
    memLp_one_iff_integrable.mp (memLp_mainXBlock Γ z i ENNReal.one_ne_top)
  have hint_b : Integrable (fun w ↦ quadBiasXBlock Γ w i) (noiseMeasure n d m) :=
    memLp_one_iff_integrable.mp (memLp_quadBiasXBlock Γ i ENNReal.one_ne_top)
  have hsplit : (fun w ↦ gradEstXBlock Γ σ δ z w i) =
      fun w ↦ mainXBlock Γ z w i + δ • quadBiasXBlock Γ w i :=
    funext fun w ↦ gradEstXBlock_eq_main_add_bias Γ hSymm hσ hδ z w i
  have hint_sb : Integrable (fun w ↦ δ • quadBiasXBlock Γ w i) (noiseMeasure n d m) :=
    hint_b.smul δ
  rw [hsplit, integral_add hint_m hint_sb, integral_smul]
  have hbias0 : ∫ w, quadBiasXBlock Γ w i ∂(noiseMeasure n d m) = 0 := by
    rw [noiseMeasure_def, integral_prod _ (noiseMeasure_def n d m ▸ hint_b)]
    exact integral_prod_eq_zero_of_odd_stdGaussian fun ξ ↦ by
      simp_rw [quadBiasXBlock_neg_fst, integral_neg]
  rw [hbias0, smul_zero, add_zero, noiseMeasure_def,
    integral_prod _ (noiseMeasure_def n d m ▸ hint_m)]
  simp_rw [integral_eta_mainXBlock Γ z _ i]
  let μx := stdGaussian (ActionSpace n d)
  let μl := stdGaussian (DualSpace m)
  let f1 (j : Fin n) (ξ : ActionSpace n d × DualSpace m) : EuclideanSpace ℝ (Fin d) :=
    (2 * ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j),
        blockProj j ((Γ.Q j).toEuclideanLin ξ.1)⟫_ℝ) • playerBlock ξ.1 i
  let f2 (j : Fin n) (ξ : ActionSpace n d × DualSpace m) : EuclideanSpace ℝ (Fin d) :=
    (2 * ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j),
        blockProj j ((Γ.A j)ᵀ.toEuclideanLin (dualBlock ξ.2 j))⟫_ℝ) • playerBlock ξ.1 i
  have hf1_int (j : Fin n) : Integrable (f1 j) (μx.prod μl) := by
    let T := (blockProj (n := n) (d := d) j).comp ((Γ.Q j).toEuclideanLin.toContinuousLinearMap)
    have hcont : Continuous (f1 j) := by
      have h1 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦
          2 * ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), T ξ.1⟫_ℝ) :=
        continuous_const.mul (continuous_const.inner (T.continuous.comp continuous_fst))
      have h2 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ playerBlock ξ.1 i) :=
        (playerBlockLM n d i).continuous_of_finiteDimensional.comp continuous_fst
      exact h1.smul h2
    refine integrable_of_norm_le_poly_stdGaussian_prod
      (C := 2 * ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * ‖T‖)
      (k₁ := 2) (k₂ := 0) hcont.aestronglyMeasurable fun ξ ↦ ?_
    dsimp only [f1]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, pow_zero, mul_one]
    have h1 : |⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), T ξ.1⟫_ℝ| ≤
        ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * (‖T‖ * (1 + ‖ξ.1‖)) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((T.le_opNorm ξ.1).trans
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))) (norm_nonneg _))
    have h2 : ‖playerBlock ξ.1 i‖ ≤ 1 + ‖ξ.1‖ := by
      have hsq : ‖playerBlock ξ.1 i‖ ^ 2 ≤ ‖ξ.1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (ξ.1 (a, b))) (Finset.mem_univ i)
      have hle : ‖playerBlock ξ.1 i‖ ≤ ‖ξ.1‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    simp only [T, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] at hmul
    rw [mul_assoc]
    linarith [show 2 * (‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ *
        (‖T‖ * (1 + ‖ξ.1‖)) * (1 + ‖ξ.1‖)) =
        2 * ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * ‖T‖ *
          (1 + ‖ξ.1‖) ^ 2 by ring]
  have hf2_int (j : Fin n) : Integrable (f2 j) (μx.prod μl) := by
    let T := (blockProj (n := n) (d := d) j).comp
      ((Γ.A j)ᵀ.toEuclideanLin.toContinuousLinearMap.comp
        ((dualBlockLM m j).toContinuousLinearMap))
    have hcont : Continuous (f2 j) := by
      have h1 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦
          2 * ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), T ξ.2⟫_ℝ) :=
        continuous_const.mul (continuous_const.inner (T.continuous.comp continuous_snd))
      have h2 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ playerBlock ξ.1 i) :=
        (playerBlockLM n d i).continuous_of_finiteDimensional.comp continuous_fst
      exact h1.smul h2
    refine integrable_of_norm_le_poly_stdGaussian_prod
      (C := 2 * ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * ‖T‖)
      (k₁ := 1) (k₂ := 1) hcont.aestronglyMeasurable fun ξ ↦ ?_
    dsimp only [f2]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, pow_one, pow_one]
    have h1 : |⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), T ξ.2⟫_ℝ| ≤
        ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * (‖T‖ * (1 + ‖ξ.2‖)) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((T.le_opNorm ξ.2).trans
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))) (norm_nonneg _))
    have h2 : ‖playerBlock ξ.1 i‖ ≤ 1 + ‖ξ.1‖ := by
      have hsq : ‖playerBlock ξ.1 i‖ ^ 2 ≤ ‖ξ.1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (ξ.1 (a, b))) (Finset.mem_univ i)
      have hle : ‖playerBlock ξ.1 i‖ ≤ ‖ξ.1‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    simp only [T, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      dualBlockLM_apply] at hmul
    rw [mul_assoc]
    linarith [show 2 * (‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ *
        (‖T‖ * (1 + ‖ξ.2‖)) * (1 + ‖ξ.1‖)) =
        2 * ‖Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j)‖ * ‖T‖ *
          (1 + ‖ξ.1‖) * (1 + ‖ξ.2‖) by ring]
  have hdecomp :
      (fun ξ : ActionSpace n d × DualSpace m ↦
        (2 * ∑ j : Fin n,
            ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j),
              blockProj j (shiftGradVec Γ ξ j)⟫_ℝ) • playerBlock ξ.1 i +
          ∑ j : Fin n, playerBlock (constraintGradVec Γ (primalPart z) j) i) =
      fun ξ ↦ (∑ j : Fin n, f1 j ξ) + (∑ j : Fin n, f2 j ξ) +
        ∑ j : Fin n, playerBlock (constraintGradVec Γ (primalPart z) j) i := by
    refine funext fun ξ ↦ ?_
    congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f1, f2, shiftGradVec_def, map_add, inner_add_right, mul_add, add_smul]
  rw [hdecomp,
    integral_add (f := fun ξ ↦ (∑ j : Fin n, f1 j ξ) + ∑ j : Fin n, f2 j ξ)
      (g := fun _ ↦ ∑ j : Fin n, playerBlock (constraintGradVec Γ (primalPart z) j) i)
      ((integrable_finsetSum Finset.univ fun j _ ↦ hf1_int j).add
        (integrable_finsetSum Finset.univ fun j _ ↦ hf2_int j)) (integrable_const _),
    integral_add (f := fun ξ ↦ ∑ j : Fin n, f1 j ξ) (g := fun ξ ↦ ∑ j : Fin n, f2 j ξ)
      (integrable_finsetSum Finset.univ fun j _ ↦ hf1_int j)
      (integrable_finsetSum Finset.univ fun j _ ↦ hf2_int j),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ (fun j _ ↦ hf1_int j),
    integral_finsetSum Finset.univ (fun j _ ↦ hf2_int j)]
  have hf2_zero : ∑ j : Fin n, ∫ ξ, f2 j ξ ∂(μx.prod μl) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact integral_prod_eq_zero_of_odd_snd_stdGaussian fun ξx ξlam ↦ by
      simp only [f2, dualBlock_neg, map_neg, inner_neg_right, mul_neg, neg_smul]
  have hf1_eq : ∑ j : Fin n, ∫ ξ, f1 j ξ ∂(μx.prod μl) =
      (2 : ℝ) • ∑ j : Fin n,
        playerBlock ((Γ.H j)ᵀ.toEuclideanLin
          (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j))) i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod_f1 : ∫ ξ, f1 j ξ ∂(μx.prod μl) =
        (2 : ℝ) • ∫ ξx,
          ⟪(Γ.H j)ᵀ.toEuclideanLin
              (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j)), ξx⟫_ℝ •
            playerBlock ξx i ∂μx := by
      have hf1_fun : f1 j = fun ξ : ActionSpace n d × DualSpace m ↦
          (2 : ℝ) • (⟪(Γ.H j)ᵀ.toEuclideanLin
              (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j)), ξ.1⟫_ℝ •
            playerBlock ξ.1 i) := by
        refine funext fun ξ ↦ ?_
        simp only [f1, inner_gradLagrangian_blockProj_Q_eq Γ (hSymm j) z ξ.1, mul_smul]
      have hint_f1_s : Integrable (fun ξ : ActionSpace n d × DualSpace m ↦
          ⟪(Γ.H j)ᵀ.toEuclideanLin
              (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j)), ξ.1⟫_ℝ •
            playerBlock ξ.1 i) (μx.prod μl) := by
        have h := (hf1_int j).smul (1 / 2 : ℝ)
        refine h.congr (ae_of_all _ fun ξ ↦ ?_)
        simp only [hf1_fun, Pi.smul_apply, smul_smul]
        congr 1
        ring
      rw [hf1_fun, integral_smul]
      congr 1
      rw [integral_prod _ hint_f1_s]
      simp only [integral_const, probReal_univ, one_smul]
    have hinner_eq : (fun ξx : ActionSpace n d ↦
        ⟪(Γ.H j)ᵀ.toEuclideanLin
            (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j)), ξx⟫_ℝ •
          playerBlock ξx i) =
        fun ξx ↦ ⟪(Γ.H j)ᵀ.toEuclideanLin
            (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j)), ξx⟫_ℝ •
          (toLp 2 fun k : Fin d ↦ ξx (i, k)) := rfl
    rw [hprod_f1, hinner_eq, integral_inner_smul_block]
    rfl
  rw [hf2_zero, add_zero, hf1_eq, Γ.playerBlock_primalPart_gapGrad_eq z i,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_add, constraintGradVec_def, playerBlock_smul]

private lemma integral_eta_mainLamBlock (Γ : QuadraticGNEGame n d m)
    (z : PrimalDualSpace n d m) (ξ : ActionSpace n d × DualSpace m) (i : Fin n) :
    ∫ η, mainLamBlock Γ z (ξ, η) i ∂(stdGaussian (ActionSpace n d)) =
      (2 * ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i),
          blockProj i (shiftGradVec Γ ξ i)⟫_ℝ) • dualBlock ξ.2 i := by
  let μ := stdGaussian (ActionSpace n d)
  let c_i (η : ActionSpace n d) : ℝ :=
    ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), η⟫_ℝ *
      ⟪shiftGradVec Γ ξ i, η⟫_ℝ * (blockNormSq i η - (d : ℝ))
  have hc_int : Integrable c_i μ := by
    have hcont : Continuous c_i := by
      have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq i η) := by
        simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
      exact ((continuous_const.inner continuous_id).mul
        (continuous_const.inner continuous_id)).mul (hbn.sub continuous_const)
    refine integrable_of_norm_le_poly_stdGaussian
      (C := ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ *
        ‖shiftGradVec Γ ξ i‖ * (1 + (d : ℝ))) (k := 4)
      hcont.aestronglyMeasurable fun η ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), η⟫_ℝ| ≤
        ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * (1 + ‖η‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    have h2 : |⟪shiftGradVec Γ ξ i, η⟫_ℝ| ≤ ‖shiftGradVec Γ ξ i‖ * (1 + ‖η‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    have h3 : |blockNormSq i η - (d : ℝ)| ≤ (1 + (d : ℝ)) * (1 + ‖η‖) ^ 2 := by
      have hbn : blockNormSq i η ≤ ‖η‖ ^ 2 := by
        rw [blockNormSq_eq_norm_sq_blockProj]
        have hsq : ‖blockProj i η‖ ^ 2 ≤ ‖η‖ ^ 2 := by
          rw [norm_sq_blockProj, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (η (a, b))) (Finset.mem_univ i)
        exact hsq
      have hle : |blockNormSq i η - (d : ℝ)| ≤ blockNormSq i η + (d : ℝ) := by
        rw [abs_le]; constructor <;> linarith [blockNormSq_nonneg i η]
      have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith [norm_nonneg η, sq_nonneg ‖η‖]
    have hmul := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
      (abs_nonneg _) (by positivity)
    linarith [show (‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * (1 + ‖η‖)) *
        (‖shiftGradVec Γ ξ i‖ * (1 + ‖η‖)) * ((1 + (d : ℝ)) * (1 + ‖η‖) ^ 2) =
        ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ *
          ‖shiftGradVec Γ ξ i‖ * (1 + (d : ℝ)) * (1 + ‖η‖) ^ 4 by ring]
  have hfun : (fun η : ActionSpace n d ↦ mainLamBlock Γ z (ξ, η) i) =
      fun η ↦ c_i η • dualBlock ξ.2 i := rfl
  rw [hfun, integral_smul_const]
  congr 1
  exact integral_inner_mul_inner_mul_blockNormSq_sub
    (Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i))
    (shiftGradVec Γ ξ i) i

private lemma inner_gradLagrangian_blockProj_AT_eq (Γ : QuadraticGNEGame n d m)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) (z : PrimalDualSpace n d m) (ξl : DualSpace m) :
    ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i),
        blockProj i ((Γ.A i)ᵀ.toEuclideanLin (dualBlock ξl i))⟫_ℝ =
      ⟪(Γ.blockA i).toEuclideanLin
          (Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i)),
        dualBlock ξl i⟫_ℝ := by
  let ni := Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)
  have hself : ⟪blockProj i ni, (Γ.A i)ᵀ.toEuclideanLin (dualBlock ξl i)⟫_ℝ =
      ⟪ni, blockProj i ((Γ.A i)ᵀ.toEuclideanLin (dualBlock ξl i))⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (blockProj_selfAdjoint i)) ni ((Γ.A i)ᵀ.toEuclideanLin (dualBlock ξl i))
  rw [← hself]
  have hadj : ⟪blockProj i ni, (Γ.A i)ᵀ.toEuclideanLin (dualBlock ξl i)⟫_ℝ =
      ⟪(Γ.A i).toEuclideanLin (blockProj i ni), dualBlock ξl i⟫_ℝ := by
    have hct : (Γ.A i)ᵀ = (Γ.A i)ᴴ := by ext; simp
    rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj]
  congr 1
  ext l
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, blockProj_apply, QuadraticGNEGame.blockA_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hblk : ni (i, a) =
        Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i) a := by
      have hb := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v a)
        (Γ.playerBlock_gradLagrangian_eq hQ (primalPart z) (dualBlock (dualPart z) i))
      exact hb
    rw [hblk, mul_comm]
  · intro j _ hji
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Unbiasedness of player `i`'s dual gradient estimator:
for symmetric `Q_i` and any `σ ≠ 0, δ ≠ 0`, `E[ζ_{λ^i}] = ∇_{λ^i} F(z)`. -/
theorem integral_gradEstLamBlock (Γ : QuadraticGNEGame n d m)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) :
    ∫ w, gradEstLamBlock Γ σ δ z w i ∂(noiseMeasure n d m) =
      dualBlock (dualPart (Γ.gapGrad z)) i := by
  have hint_m : Integrable (fun w ↦ mainLamBlock Γ z w i) (noiseMeasure n d m) :=
    memLp_one_iff_integrable.mp (memLp_mainLamBlock Γ z i ENNReal.one_ne_top)
  have hint_b : Integrable (fun w ↦ quadBiasLamBlock Γ w i) (noiseMeasure n d m) :=
    memLp_one_iff_integrable.mp (memLp_quadBiasLamBlock Γ i ENNReal.one_ne_top)
  have hsplit : (fun w ↦ gradEstLamBlock Γ σ δ z w i) =
      fun w ↦ mainLamBlock Γ z w i + δ • quadBiasLamBlock Γ w i :=
    funext fun w ↦ gradEstLamBlock_eq_main_add_bias Γ hQ hσ hδ z w
  have hint_sb : Integrable (fun w ↦ δ • quadBiasLamBlock Γ w i) (noiseMeasure n d m) :=
    hint_b.smul δ
  rw [hsplit, integral_add hint_m hint_sb, integral_smul]
  have hbias0 : ∫ w, quadBiasLamBlock Γ w i ∂(noiseMeasure n d m) = 0 := by
    rw [noiseMeasure_def, integral_prod _ (noiseMeasure_def n d m ▸ hint_b)]
    exact integral_prod_eq_zero_of_odd_stdGaussian fun ξ ↦ by
      simp_rw [quadBiasLamBlock_neg_fst, integral_neg]
  rw [hbias0, smul_zero, add_zero, noiseMeasure_def,
    integral_prod _ (noiseMeasure_def n d m ▸ hint_m)]
  simp_rw [integral_eta_mainLamBlock Γ z _ i]
  let μx := stdGaussian (ActionSpace n d)
  let μl := stdGaussian (DualSpace m)
  let g1 (ξ : ActionSpace n d × DualSpace m) : EuclideanSpace ℝ (Fin (m i)) :=
    (2 * ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i),
        blockProj i ((Γ.Q i).toEuclideanLin ξ.1)⟫_ℝ) • dualBlock ξ.2 i
  let g2 (ξ : ActionSpace n d × DualSpace m) : EuclideanSpace ℝ (Fin (m i)) :=
    (2 * ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i),
        blockProj i ((Γ.A i)ᵀ.toEuclideanLin (dualBlock ξ.2 i))⟫_ℝ) • dualBlock ξ.2 i
  have hg1_int : Integrable g1 (μx.prod μl) := by
    let T := (blockProj (n := n) (d := d) i).comp ((Γ.Q i).toEuclideanLin.toContinuousLinearMap)
    have hcont : Continuous g1 := by
      have h1 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦
          2 * ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), T ξ.1⟫_ℝ) :=
        continuous_const.mul (continuous_const.inner (T.continuous.comp continuous_fst))
      have h2 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ dualBlock ξ.2 i) :=
        (dualBlockLM m i).continuous_of_finiteDimensional.comp continuous_snd
      exact h1.smul h2
    refine integrable_of_norm_le_poly_stdGaussian_prod
      (C := 2 * ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * ‖T‖)
      (k₁ := 1) (k₂ := 1) hcont.aestronglyMeasurable fun ξ ↦ ?_
    dsimp only [g1]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, pow_one, pow_one]
    have h1 : |⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), T ξ.1⟫_ℝ| ≤
        ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * (‖T‖ * (1 + ‖ξ.1‖)) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((T.le_opNorm ξ.1).trans
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))) (norm_nonneg _))
    have h2 : ‖dualBlock ξ.2 i‖ ≤ 1 + ‖ξ.2‖ := by
      have hsq : ‖dualBlock ξ.2 i‖ ^ 2 ≤ ‖ξ.2‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
        simp only [dualBlock_apply]
        exact Finset.single_le_sum
          (f := fun a : Fin n ↦ ∑ b : Fin (m a), ξ.2 ⟨a, b⟩ ^ 2)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (ξ.2 ⟨a, b⟩)) (Finset.mem_univ i)
      have hle : ‖dualBlock ξ.2 i‖ ≤ ‖ξ.2‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    simp only [T, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] at hmul
    rw [mul_assoc]
    linarith [show 2 * (‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ *
        (‖T‖ * (1 + ‖ξ.1‖)) * (1 + ‖ξ.2‖)) =
        2 * ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * ‖T‖ *
          (1 + ‖ξ.1‖) * (1 + ‖ξ.2‖) by ring]
  have hg2_int : Integrable g2 (μx.prod μl) := by
    let T := (blockProj (n := n) (d := d) i).comp
      ((Γ.A i)ᵀ.toEuclideanLin.toContinuousLinearMap.comp
        ((dualBlockLM m i).toContinuousLinearMap))
    have hcont : Continuous g2 := by
      have h1 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦
          2 * ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), T ξ.2⟫_ℝ) :=
        continuous_const.mul (continuous_const.inner (T.continuous.comp continuous_snd))
      have h2 : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ dualBlock ξ.2 i) :=
        (dualBlockLM m i).continuous_of_finiteDimensional.comp continuous_snd
      exact h1.smul h2
    refine integrable_of_norm_le_poly_stdGaussian_prod
      (C := 2 * ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * ‖T‖)
      (k₁ := 0) (k₂ := 2) hcont.aestronglyMeasurable fun ξ ↦ ?_
    dsimp only [g2]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
    simp only [pow_zero]
    have h1 : |⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), T ξ.2⟫_ℝ| ≤
        ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * (‖T‖ * (1 + ‖ξ.2‖)) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((T.le_opNorm ξ.2).trans
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))) (norm_nonneg _))
    have h2 : ‖dualBlock ξ.2 i‖ ≤ 1 + ‖ξ.2‖ := by
      have hsq : ‖dualBlock ξ.2 i‖ ^ 2 ≤ ‖ξ.2‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
        simp only [dualBlock_apply]
        exact Finset.single_le_sum
          (f := fun a : Fin n ↦ ∑ b : Fin (m a), ξ.2 ⟨a, b⟩ ^ 2)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (ξ.2 ⟨a, b⟩)) (Finset.mem_univ i)
      have hle : ‖dualBlock ξ.2 i‖ ≤ ‖ξ.2‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    simp only [T, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      dualBlockLM_apply] at hmul
    rw [mul_assoc]
    linarith [show 2 * (‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ *
        (‖T‖ * (1 + ‖ξ.2‖)) * (1 + ‖ξ.2‖)) =
        2 * ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ * ‖T‖ * 1 *
          (1 + ‖ξ.2‖) ^ 2 by ring]
  have hdecomp :
      (fun ξ : ActionSpace n d × DualSpace m ↦
        (2 * ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i),
            blockProj i (shiftGradVec Γ ξ i)⟫_ℝ) • dualBlock ξ.2 i) =
      fun ξ ↦ g1 ξ + g2 ξ := by
    refine funext fun ξ ↦ ?_
    simp only [g1, g2, shiftGradVec_def, map_add, inner_add_right, mul_add, add_smul]
  rw [hdecomp, integral_add hg1_int hg2_int]
  have hg1_zero : ∫ ξ, g1 ξ ∂(μx.prod μl) = 0 :=
    integral_prod_eq_zero_of_odd_fst_stdGaussian fun ξx ξlam ↦ by
      simp only [g1, map_neg, inner_neg_right, mul_neg, neg_smul]
  rw [hg1_zero, zero_add]
  let q := (Γ.blockA i).toEuclideanLin
    (Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i))
  have hg2_fun : g2 = fun ξ : ActionSpace n d × DualSpace m ↦
      (2 : ℝ) • (⟪q, dualBlock ξ.2 i⟫_ℝ • dualBlock ξ.2 i) := by
    refine funext fun ξ ↦ ?_
    simp only [g2, q, inner_gradLagrangian_blockProj_AT_eq Γ hQ z ξ.2, mul_smul]
  have hg2_snd : ∫ ξ, g2 ξ ∂(μx.prod μl) =
      (2 : ℝ) • ∫ ξl, ⟪q, dualBlock ξl i⟫_ℝ • dualBlock ξl i ∂μl := by
    rw [hg2_fun, integral_smul]
    congr 1
    have hint_s : Integrable (fun ξ : ActionSpace n d × DualSpace m ↦
        ⟪q, dualBlock ξ.2 i⟫_ℝ • dualBlock ξ.2 i) (μx.prod μl) := by
      have h := hg2_int.smul (1 / 2 : ℝ)
      refine h.congr (ae_of_all _ fun ξ ↦ ?_)
      simp only [hg2_fun, Pi.smul_apply, smul_smul]
      congr 1
      ring
    rw [integral_prod _ hint_s]
    simp [integral_const, probReal_univ]
  rw [hg2_snd, Γ.dualBlock_dualPart_gapGrad_eq z i]
  congr 1
  let B : DualSpace m →L[ℝ] EuclideanSpace ℝ (Fin (m i)) :=
    (dualBlockLM m i).toContinuousLinearMap
  have hq_adj : ∀ ξl : DualSpace m, ⟪q, dualBlock ξl i⟫_ℝ = ⟪B.adjoint q, ξl⟫_ℝ := fun ξl ↦ by
    change ⟪q, B ξl⟫_ℝ = ⟪B.adjoint q, ξl⟫_ℝ
    exact (ContinuousLinearMap.adjoint_inner_left B ξl q).symm
  simp_rw [hq_adj]
  have hcomm := B.integral_comp_comm
    (φ := fun ξl : DualSpace m ↦ ⟪B.adjoint q, ξl⟫_ℝ • ξl)
    (by
      have hid : MemLp (id : DualSpace m → DualSpace m) 2 μl := by
        rw [← memLp_norm_iff measurable_id.aestronglyMeasurable]
        exact memLp_of_norm_le_poly_stdGaussian (C := 1) (k := 1)
          continuous_norm.aestronglyMeasurable
          (fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)]
            linarith [norm_nonneg u])
          ENNReal.ofNat_ne_top
      have hlin : MemLp (fun ξl : DualSpace m ↦ ⟪B.adjoint q, ξl⟫_ℝ) 2 μl :=
        memLp_of_norm_le_poly_stdGaussian (C := ‖B.adjoint q‖) (k := 1)
          (continuous_const.inner continuous_id).aestronglyMeasurable
          (fun u ↦ (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))
          ENNReal.ofNat_ne_top
      exact memLp_one_iff_integrable.mp (hlin.smul hid))
  simp only [map_smul] at hcomm
  change ∫ ξl, ⟪B.adjoint q, ξl⟫_ℝ • B ξl ∂μl = q
  rw [hcomm, integral_inner_smul_stdGaussian (B.adjoint q)]
  ext l
  have h1 : B (B.adjoint q) l = ⟪B (B.adjoint q), EuclideanSpace.single l (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  have h2 : q l = ⟪q, EuclideanSpace.single l (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right]
  have hBadj : B.adjoint (EuclideanSpace.single l (1 : ℝ)) =
      EuclideanSpace.single ⟨i, l⟩ (1 : ℝ) := by
    apply ext_inner_left ℝ
    intro ξl
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪B ξl, EuclideanSpace.single l (1 : ℝ)⟫_ℝ =
      ⟪ξl, EuclideanSpace.single ⟨i, l⟩ (1 : ℝ)⟫_ℝ
    simp [B, EuclideanSpace.inner_single_right]
  rw [hBadj, ContinuousLinearMap.adjoint_inner_left]
  congr 1
  ext r
  simp only [B, LinearMap.coe_toContinuousLinearMap', dualBlockLM_apply, dualBlock_apply]
  by_cases hr : r = l
  · subst hr; simp
  · simp [hr]

/-- Unbiasedness of the full stacked zero-order gradient estimator:
for symmetric `Q_j` and any `σ ≠ 0, δ ≠ 0`, `E[gradEst Γ σ δ z w] = ∇ F(z)`. -/
theorem integral_gradEst (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) :
    ∫ w, gradEst Γ σ δ z w ∂(noiseMeasure n d m) = Γ.gapGrad z := by
  have hint := integrable_gradEst_noise Γ hSymm hσ hδ z
  ext k
  have hproj : (∫ w, gradEst Γ σ δ z w ∂(noiseMeasure n d m)) k =
      ∫ w, (gradEst Γ σ δ z w) k ∂(noiseMeasure n d m) := by
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint
    exact hcomm.symm
  rw [hproj]
  cases k with
  | inl p =>
    rcases p with ⟨i, a⟩
    have hcoord : (fun w ↦ (gradEst Γ σ δ z w) (Sum.inl (i, a))) =
        fun w ↦ (gradEstXBlock Γ σ δ z w i) a := rfl
    rw [hcoord]
    have hint_x : Integrable (fun w ↦ gradEstXBlock Γ σ δ z w i) (noiseMeasure n d m) := by
      have hcomp : (fun w ↦ gradEstXBlock Γ σ δ z w i) =
          fun w ↦ playerBlock (primalPart (gradEst Γ σ δ z w)) i :=
        funext fun _ ↦ rfl
      rw [hcomp]
      exact ((playerBlockLM n d i).toContinuousLinearMap.comp
        (primalPartCLM n d m)).integrable_comp hint
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hint_x
    change (∫ w, (EuclideanSpace.proj (𝕜 := ℝ) a) (gradEstXBlock Γ σ δ z w i)
      ∂(noiseMeasure n d m)) = (Γ.gapGrad z) (Sum.inl (i, a))
    rw [hcomm]
    change (∫ w, gradEstXBlock Γ σ δ z w i ∂(noiseMeasure n d m)) a =
      (Γ.gapGrad z) (Sum.inl (i, a))
    rw [integral_gradEstXBlock Γ hSymm hσ hδ z i]
    rfl
  | inr q =>
    rcases q with ⟨i, l⟩
    have hcoord : (fun w ↦ (gradEst Γ σ δ z w) (Sum.inr ⟨i, l⟩)) =
        fun w ↦ (gradEstLamBlock Γ σ δ z w i) l := rfl
    rw [hcoord]
    have hint_l : Integrable (fun w ↦ gradEstLamBlock Γ σ δ z w i) (noiseMeasure n d m) := by
      have hcomp : (fun w ↦ gradEstLamBlock Γ σ δ z w i) =
          fun w ↦ dualBlock (dualPart (gradEst Γ σ δ z w)) i :=
        funext fun _ ↦ rfl
      rw [hcomp]
      exact ((dualBlockLM m i).toContinuousLinearMap.comp
        (dualPartCLM n d m)).integrable_comp hint
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) l).integral_comp_comm hint_l
    change (∫ w, (EuclideanSpace.proj (𝕜 := ℝ) l) (gradEstLamBlock Γ σ δ z w i)
      ∂(noiseMeasure n d m)) = (Γ.gapGrad z) (Sum.inr ⟨i, l⟩)
    rw [hcomm]
    change (∫ w, gradEstLamBlock Γ σ δ z w i ∂(noiseMeasure n d m)) l =
      (Γ.gapGrad z) (Sum.inr ⟨i, l⟩)
    rw [integral_gradEstLamBlock Γ (hSymm i) hσ hδ z]
    rfl

end Unbiasedness

end Papers.arxiv_2512_18330
