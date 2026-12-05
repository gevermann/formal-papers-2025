module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Papers.arxiv_2512_18330.AlgorithmIterates

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Orthogonal `range(H) ⊕ ker(H)` Iterate Convergence and Main Theorem

This module formalizes the orthogonal `range(H) ⊕ ker(H)` iterate decomposition
(`main.tex:563–602`), the second-moment gap-bound counterexample for `\eqref{eq:lem}`
(`main.tex:546`), and the unconditional Theorem 1 (`\label{th:main}`, `main.tex:529–531`) of
Tatiana Tatarenko and Lucas Wey Hacker, *"Learning Generalized Nash Equilibria in Non-Monotone
Games with Quadratic Costs"* (`arXiv:2512.18330v1`).

## Main declarations

- `Papers.arxiv_2512_18330.tendsto_algIter_ae_of_ae_bdd`: orthogonal `range(H) ⊕ ker(H)` iterate
  convergence (`main.tex:563–602`) under almost-sure iterate boundedness, combining
  Robbins–Siegmund on `z^r(t)` with Hilbert-space martingale-difference convergence on `z^k(t)`.
- `Papers.arxiv_2512_18330.exists_counterexample_second_moment_gap_bound`: counterexample to
  `\eqref{eq:lem}` (`main.tex:546`) via the 2-player, 1-dimensional game `Q_0 = diag(1, 2)`,
  `Q_1 = 0`, `r = 0`, `k = 0`, `A = 0`, `b = 0`, `m = 0` (`μ_F = 2`), where `F(z(s)) = 0` along
  `z(s) = mkPrimalDual (0, s) 0` while `E[‖gradEst Γ σ δ (z(s)) w‖^2] ≥ 328 s^2`.
- `Papers.arxiv_2512_18330.main_convergence_theorem`: unconditional Theorem 1 (`\label{th:main}`,
  `main.tex:529–531`) without assuming `ker(G) = ⊥`, proving `E[F(z(t))] = O(1 / t)`,
  `F(z(t)) → 0` a.s., `z(t) → z_∞` a.s. with `F(z_∞) = 0`, and `x(t) → x_∞` a.s. to a GNE `x_∞`.

## Formalization Notes

In the proof of Theorem 1 (`arXiv:2512.18330v1`), the intermediate steps `\eqref{eq:lem}`
(`main.tex:546`, `E_t[‖ζ(t)‖^2] ≤ M (F(z(t)) + δ^2)`) and `main.tex:556` (`F(z) → ∞` as
`‖z‖ → ∞`) fail when `ker(G) ≠ ⊥`
(`Papers.arxiv_2512_18330.exists_counterexample_second_moment_gap_bound` and
`Papers.arxiv_2512_18330.exists_noncoercive_gap_of_ker_ne_bot`). Theorem 1
nevertheless holds unconditionally without `ker(G) = ⊥` by applying Robbins–Siegmund and discrete
Gronwall directly to `U_t = ‖z(t) - z^*‖^2`, followed by Polyak–Łojasiewicz smoothness contraction
and Chung's lemma (`Papers.arxiv_2512_18330.main_convergence_theorem`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Matrix InnerProductSpace WithLp Topology
open scoped ENNReal RealInnerProductSpace BigOperators Asymptotics

namespace Papers.arxiv_2512_18330

/-! ### Part 5: Orthogonal `range(H) ⊕ ker(H)` Convergence and Theorem 1 -/

section MainConvergence

variable {n d : ℕ} {m : Fin n → ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma gap_continuous (Γ : QuadraticGNEGame n d m) : Continuous Γ.gap := by
  have hfun : Γ.gap = fun z ↦
      ‖Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap z + Γ.stackedOffset‖ ^ 2 :=
    funext fun z ↦ Γ.gap_eq_norm_sq_stacked z
  rw [hfun]
  exact ((Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap.continuous.add
    continuous_const).norm).pow 2

private lemma gapGrad_continuous (Γ : QuadraticGNEGame n d m) : Continuous Γ.gapGrad := by
  have hfun : Γ.gapGrad = fun z ↦
      Γ.gapHessian.toEuclideanLin.toContinuousLinearMap z +
        (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin Γ.stackedOffset :=
    funext fun z ↦ Γ.gapGrad_eq_gapHessian_add z
  rw [hfun]
  exact Γ.gapHessian.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const

private lemma integrable_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  refine (memLp_one_iff_integrable.mp (MemLp.fun_mul hf.norm hg.norm)).mono
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

private lemma measurable_gradEst_comp {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    (Γ : QuadraticGNEGame n d m) (σ δ : ℝ)
    {Z : Ω' → PrimalDualSpace n d m} {W : Ω' → NoiseSpace n d m}
    (hZ : Measurable[mΩ'] Z) (hW : Measurable[mΩ'] W) :
    Measurable[mΩ'] (fun ω ↦ gradEst Γ σ δ (Z ω) (W ω)) :=
  @Measurable.comp Ω' (PrimalDualSpace n d m × NoiseSpace n d m) (PrimalDualSpace n d m)
    mΩ' Prod.instMeasurableSpace inferInstance
    (fun p ↦ gradEst Γ σ δ p.1 p.2) (fun ω ↦ (Z ω, W ω))
    (gradEst_continuous Γ σ δ).measurable (hZ.prodMk hW)

private lemma starProjection_pythagoras_gapHessian (Γ : QuadraticGNEGame n d m)
    (v : PrimalDualSpace n d m) :
    ‖v‖ ^ 2 = ‖(LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection v‖ ^ 2 +
      ‖(LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection v‖ ^ 2 := by
  let Pr := (LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection
  let Pk := (LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection
  have horth : ⟪Pr v, Pk v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ v)
      (Γ.orthogonal_range_gapHessian.symm ▸ Submodule.starProjection_apply_mem _ v)
  conv_lhs => rw [← Γ.starProjection_range_add_ker_gapHessian_apply v]
  rw [norm_add_sq_real (Pr v) (Pk v), horth]
  ring

private lemma starProjection_range_norm_sq_le (Γ : QuadraticGNEGame n d m)
    (v : PrimalDualSpace n d m) :
    ‖(LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  linarith [starProjection_pythagoras_gapHessian Γ v,
    sq_nonneg ‖(LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection v‖]

private lemma starProjection_ker_norm_sq_le (Γ : QuadraticGNEGame n d m)
    (v : PrimalDualSpace n d m) :
    ‖(LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  linarith [starProjection_pythagoras_gapHessian Γ v,
    sq_nonneg ‖(LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection v‖]

private lemma integral_norm_sq_starProjection_ker_sub_le (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) :
    ∫ w, ‖(LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection
        (gradEst Γ σ δ z w - Γ.gapGrad z)‖ ^ 2 ∂(noiseMeasure n d m) ≤
      2 * (∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m)) +
        2 * ‖Γ.gapGrad z‖ ^ 2 := by
  let Pk := (LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection
  have hdom : ∀ w, ‖Pk (gradEst Γ σ δ z w - Γ.gapGrad z)‖ ^ 2 ≤
      2 * ‖gradEst Γ σ δ z w‖ ^ 2 + 2 * ‖Γ.gapGrad z‖ ^ 2 := by
    intro w
    have h1 : ‖Pk (gradEst Γ σ δ z w - Γ.gapGrad z)‖ ^ 2 ≤
        ‖gradEst Γ σ δ z w - Γ.gapGrad z‖ ^ 2 := starProjection_ker_norm_sq_le Γ _
    have htri : ‖gradEst Γ σ δ z w - Γ.gapGrad z‖ ≤
        ‖gradEst Γ σ δ z w‖ + ‖Γ.gapGrad z‖ := norm_sub_le _ _
    have h2 : ‖gradEst Γ σ δ z w - Γ.gapGrad z‖ ^ 2 ≤
        2 * ‖gradEst Γ σ δ z w‖ ^ 2 + 2 * ‖Γ.gapGrad z‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖gradEst Γ σ δ z w‖ - ‖Γ.gapGrad z‖)]
    exact h1.trans h2
  have hint1 : Integrable (fun w ↦ ‖gradEst Γ σ δ z w‖ ^ 2) (noiseMeasure n d m) :=
    (memLp_gradEst_noise Γ hSymm hσ hδ z ENNReal.ofNat_ne_top).norm.integrable_sq
  have hint_rhs : Integrable (fun w ↦ 2 * ‖gradEst Γ σ δ z w‖ ^ 2 + 2 * ‖Γ.gapGrad z‖ ^ 2)
      (noiseMeasure n d m) :=
    (hint1.const_mul 2).add (integrable_const (2 * ‖Γ.gapGrad z‖ ^ 2))
  have hf_w_cont : Continuous (fun w ↦ ‖Pk (gradEst Γ σ δ z w - Γ.gapGrad z)‖ ^ 2) :=
    (Pk.continuous.comp (((gradEst_continuous Γ σ δ).comp
      (continuous_const.prodMk continuous_id)).sub continuous_const)).norm.pow 2
  have hint_lhs : Integrable (fun w ↦ ‖Pk (gradEst Γ σ δ z w - Γ.gapGrad z)‖ ^ 2)
      (noiseMeasure n d m) := by
    refine hint_rhs.mono hf_w_cont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    have hnn : 0 ≤ 2 * ‖gradEst Γ σ δ z w‖ ^ 2 + 2 * ‖Γ.gapGrad z‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hdom w
  calc
    ∫ w, ‖Pk (gradEst Γ σ δ z w - Γ.gapGrad z)‖ ^ 2 ∂(noiseMeasure n d m)
        ≤ ∫ w, (2 * ‖gradEst Γ σ δ z w‖ ^ 2 + 2 * ‖Γ.gapGrad z‖ ^ 2) ∂(noiseMeasure n d m) :=
      integral_mono hint_lhs hint_rhs hdom
    _ = 2 * (∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m)) + 2 * ‖Γ.gapGrad z‖ ^ 2 := by
      rw [integral_add (hint1.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]

private lemma sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  linarith [sq_nonneg (a - b), show (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 by ring]

private lemma norm_sq_clm_add_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (b z : E) : ‖T z + b‖ ^ 2 ≤ 2 * ‖T‖ ^ 2 * ‖z‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖T z + b‖ ≤ ‖T‖ * ‖z‖ + ‖b‖ :=
    (norm_add_le (T z) b).trans (add_le_add (T.le_opNorm z) le_rfl)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (sq_add_le_two_mul_sq (‖T‖ * ‖z‖) ‖b‖)
  linarith [show 2 * (‖T‖ * ‖z‖) ^ 2 = 2 * ‖T‖ ^ 2 * ‖z‖ ^ 2 by ring]

private lemma condExp_norm_sq_starProjection_ker_sub_ae_le [IsProbabilityMeasure P]
    (Γ : QuadraticGNEGame n d m) (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm)
    {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → PrimalDualSpace n d m}
    (hZ_adp : StronglyAdapted ℱ Z) (hZ_lp : ∀ t, MemLp (Z t) 2 P)
    {W : ℕ → Ω → NoiseSpace n d m}
    (hW_meas : ∀ t, Measurable (W t))
    (hW_ind : ∀ t, Indep (MeasurableSpace.comap (W t) inferInstance) (ℱ t) P)
    (hW_law : ∀ t, HasLaw (W t) (noiseMeasure n d m) P) (t : ℕ) :
    let Pk := (LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection
    let HCL := Γ.gapHessian.toEuclideanLin.toContinuousLinearMap
    let b₀ := (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin Γ.stackedOffset
    P[fun ω ↦ ‖Pk (gradEst Γ σ δ (Z t ω) (W t ω) - Γ.gapGrad (Z t ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ 2 * (∫ w, ‖gradEst Γ σ δ (Z t ω) w‖ ^ 2 ∂(noiseMeasure n d m)) +
        2 * (2 * ‖HCL‖ ^ 2 * ‖Z t ω‖ ^ 2 + 2 * ‖b₀‖ ^ 2) := by
  dsimp only
  let Pk := (LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection
  let HCL := Γ.gapHessian.toEuclideanLin.toContinuousLinearMap
  let b₀ := (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin Γ.stackedOffset
  let fsq : PrimalDualSpace n d m × NoiseSpace n d m → ℝ :=
    fun p ↦ ‖Pk (gradEst Γ σ δ p.1 p.2 - Γ.gapGrad p.1)‖ ^ 2
  have hfsq_cont : Continuous fsq :=
    (Pk.continuous.comp ((gradEst_continuous Γ σ δ).sub
      ((gapGrad_continuous Γ).comp continuous_fst))).norm.pow 2
  have hgrad_lp : MemLp (fun ω ↦ Γ.gapGrad (Z t ω)) 2 P := by
    have hfun : (fun ω ↦ Γ.gapGrad (Z t ω)) = fun ω ↦ HCL (Z t ω) + b₀ :=
      funext fun ω ↦ Γ.gapGrad_eq_gapHessian_add (Z t ω)
    rw [hfun]
    exact (memLp_two_comp_clm HCL (hZ_lp t)).add (memLp_const b₀)
  have hdiff_lp : MemLp (fun ω ↦ gradEst Γ σ δ (Z t ω) (W t ω) - Γ.gapGrad (Z t ω)) 2 P :=
    (memLp_two_gradEst_comp Γ hSymm hσ hδ (ℱ.le t) (hZ_adp t).measurable (hZ_lp t)
      (hW_meas t) (hW_ind t) (hW_law t)).sub hgrad_lp
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (f := fsq) (ℱ.le t) (hZ_adp t).measurable (hW_meas t) (hW_ind t)
    hfsq_cont.stronglyMeasurable ((memLp_two_comp_clm Pk hdiff_lp).norm.integrable_sq)
  filter_upwards [hce] with ω hω
  rw [hω, (hW_law t).map_eq]
  dsimp only [fsq, Pk]
  have hgrad_b : ‖Γ.gapGrad (Z t ω)‖ ^ 2 ≤ 2 * ‖HCL‖ ^ 2 * ‖Z t ω‖ ^ 2 + 2 * ‖b₀‖ ^ 2 := by
    rw [Γ.gapGrad_eq_gapHessian_add (Z t ω)]
    exact norm_sq_clm_add_le HCL b₀ (Z t ω)
  have hint_ker := integral_norm_sq_starProjection_ker_sub_le Γ hSymm hσ hδ (Z t ω)
  calc
    ∫ w, ‖(LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection
          (gradEst Γ σ δ (Z t ω) w - Γ.gapGrad (Z t ω))‖ ^ 2 ∂(noiseMeasure n d m)
        ≤ 2 * (∫ w, ‖gradEst Γ σ δ (Z t ω) w‖ ^ 2 ∂(noiseMeasure n d m)) +
            2 * ‖Γ.gapGrad (Z t ω)‖ ^ 2 := hint_ker
    _ ≤ 2 * (∫ w, ‖gradEst Γ σ δ (Z t ω) w‖ ^ 2 ∂(noiseMeasure n d m)) +
          2 * (2 * ‖HCL‖ ^ 2 * ‖Z t ω‖ ^ 2 + 2 * ‖b₀‖ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad_b zero_le_two)

/-- Orthogonal `range(H) ⊕ ker(H)` iterate convergence (`main.tex:563–602`): whenever `Γ` is a
standing game with a GNE, `0 < μ_F`, `γ_t = g / (t + 1)` with `g > 0`, and the iterates
`z(t)` are almost surely bounded, the range component `z^r(t)` converges to `0` almost surely
(by Robbins–Siegmund) and the kernel component `z^k(t)` converges to a random `z^k_∞ ∈ ker(H)`
almost surely (by Hilbert-space martingale-difference series convergence), so `z(t) → z_∞` a.s.
with `F(z_∞) = 0` and `x(t) → x_∞` a.s. to a GNE `x_∞`. -/
theorem tendsto_algIter_ae_of_ae_bdd [IsProbabilityMeasure P] (Γ : QuadraticGNEGame n d m)
    (hStand : Γ.IsStandingGame) (hExist : Γ.HasGNE) (hmu : 0 < Γ.muF)
    {σ δ g : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0) (hg : 0 < g)
    (z₀ : PrimalDualSpace n d m) {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → NoiseSpace n d m}
    (hW_meas : ∀ t, Measurable (W t)) (hW_adp : ∀ t, Measurable[ℱ (t + 1)] (W t))
    (hW_ind : ∀ t, Indep (MeasurableSpace.comap (W t) inferInstance) (ℱ t) P)
    (hW_law : ∀ t, HasLaw (W t) (noiseMeasure n d m) P)
    (hbdd : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ t : ℕ,
      ‖algIter Γ σ δ (fun t ↦ g / ((t : ℝ) + 1)) z₀ W t ω‖ ≤ B) :
    let γ : ℕ → ℝ := fun t ↦ g / ((t : ℝ) + 1)
    (∀ᵐ ω ∂P, ∃ z_inf : PrimalDualSpace n d m,
      Tendsto (fun t ↦ algIter Γ σ δ γ z₀ W t ω) atTop (𝓝 z_inf) ∧ Γ.gap z_inf = 0) ∧
    (∀ᵐ ω ∂P, ∃ x_inf : ActionSpace n d,
      Tendsto (fun t ↦ algActionIter Γ σ δ γ z₀ W t ω) atTop (𝓝 x_inf) ∧ Γ.IsGNE x_inf) := by
  dsimp only
  set γ : ℕ → ℝ := fun t ↦ g / ((t : ℝ) + 1)
  obtain ⟨x_star, hx_star⟩ := hExist
  obtain ⟨lam_star, hgap_star⟩ := (Γ.isGNE_iff_exists_gap_eq_zero hStand x_star).mp hx_star
  let z_star : PrimalDualSpace n d m := mkPrimalDual x_star lam_star
  have hGz_star : Γ.stackedMatrix.toEuclideanLin z_star + Γ.stackedOffset = 0 := by
    rw [Γ.gap_eq_norm_sq_stacked] at hgap_star
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgap_star)
  have hgrad_z_star : Γ.gapGrad z_star = 0 := by
    rw [Γ.gapGrad_def, hGz_star, map_zero, smul_zero]
  let H : PrimalDualSpace n d m →ₗ[ℝ] PrimalDualSpace n d m := Γ.gapHessian.toEuclideanLin
  let HCL : PrimalDualSpace n d m →L[ℝ] PrimalDualSpace n d m := H.toContinuousLinearMap
  let b₀ : PrimalDualSpace n d m :=
    (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin Γ.stackedOffset
  let Pr : PrimalDualSpace n d m →L[ℝ] PrimalDualSpace n d m :=
    (LinearMap.range H).starProjection
  let Pk : PrimalDualSpace n d m →L[ℝ] PrimalDualSpace n d m :=
    (LinearMap.ker H).starProjection
  let Z : ℕ → Ω → PrimalDualSpace n d m := algIter Γ σ δ γ z₀ W
  let zr : ℕ → Ω → PrimalDualSpace n d m := fun t ω ↦ Pr (Z t ω - z_star)
  let zk : ℕ → Ω → PrimalDualSpace n d m := fun t ω ↦ Pk (Z t ω - z_star)
  let ξ_diff : ℕ → Ω → PrimalDualSpace n d m :=
    fun t ω ↦ gradEst Γ σ δ (Z t ω) (W t ω) - Γ.gapGrad (Z t ω)
  have hadp := algIter_stronglyAdapted Γ σ δ γ z₀ hW_adp
  have hlp := algIter_memLp_two Γ hStand.1 hσ hδ γ z₀ hW_meas hW_adp hW_ind hW_law
  have hgrad_eq : ∀ z, Γ.gapGrad z = H (Pr (z - z_star)) := by
    intro z
    have hdiff : Γ.gapGrad z = H (z - z_star) := by
      rw [← sub_zero (Γ.gapGrad z), ← hgrad_z_star, Γ.gapGrad_eq_gapHessian_add,
        Γ.gapGrad_eq_gapHessian_add]
      simp [H, map_sub]
    rw [hdiff]
    conv_lhs => rw [← Γ.starProjection_range_add_ker_gapHessian_apply (z - z_star)]
    rw [map_add, Γ.gapHessian_apply_starProjection_ker, add_zero]
  have hzr_succ : ∀ t ω, zr (t + 1) ω =
      zr t ω - γ t • (H (zr t ω) + Pr (ξ_diff t ω)) := by
    intro t ω
    have h1 : Z (t + 1) ω - z_star =
        (Z t ω - z_star) - γ t • (H (zr t ω) + ξ_diff t ω) := by
      simp only [Z, algIter_succ, ξ_diff, hgrad_eq (Z t ω), zr]
      abel_nf
    have hPrH : Pr (H (zr t ω)) = H (zr t ω) := by
      have hmem : H (zr t ω) ∈ LinearMap.range H := ⟨zr t ω, rfl⟩
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    dsimp only [zr]
    rw [h1, map_sub, map_smul, map_add, hPrH]
  have hzk_succ : ∀ t ω, zk (t + 1) ω = zk t ω - γ t • Pk (ξ_diff t ω) := by
    intro t ω
    have h1 : Z (t + 1) ω - z_star =
        (Z t ω - z_star) - γ t • (H (zr t ω) + ξ_diff t ω) := by
      simp only [Z, algIter_succ, ξ_diff, hgrad_eq (Z t ω), zr]
      abel_nf
    have hPkH : Pk (H (zr t ω)) = 0 :=
      Γ.starProjection_ker_gapHessian_apply_gapHessian (zr t ω)
    dsimp only [zk]
    rw [h1, map_sub, map_smul, map_add, hPkH, zero_add]
  have hzr_adp : StronglyAdapted ℱ zr := fun t ↦
    Pr.continuous.stronglyMeasurable.comp_measurable ((hadp t).measurable.sub measurable_const)
  have hzr_lp : ∀ t, MemLp (zr t) 2 P := fun t ↦
    memLp_two_comp_clm Pr ((hlp t).sub (memLp_const z_star))
  have hgrad_lp : ∀ t, MemLp (fun ω ↦ Γ.gapGrad (Z t ω)) 2 P := by
    intro t
    have hfun : (fun ω ↦ Γ.gapGrad (Z t ω)) = fun ω ↦ HCL (Z t ω) + b₀ :=
      funext fun ω ↦ Γ.gapGrad_eq_gapHessian_add (Z t ω)
    rw [hfun]
    exact (memLp_two_comp_clm HCL (hlp t)).add (memLp_const b₀)
  have hξ_lp : ∀ t, MemLp (ξ_diff t) 2 P := fun t ↦
    (memLp_two_gradEst_comp Γ hStand.1 hσ hδ (ℱ.le t) (hadp t).measurable (hlp t)
      (hW_meas t) (hW_ind t) (hW_law t)).sub (hgrad_lp t)
  obtain ⟨_, _, _, C_bias, C₁, C₂, hCbias, hC₁, hC₂, _, hquad_le⟩ :=
    exists_quad_eq_and_le_integral_norm_sq_gradEst Γ hStand.1 hσ hδ
  have hγ_sq_sum : Summable (fun t : ℕ ↦ (γ t) ^ 2) := by
    have h1 := (isRobbinsMonroStepSize_one_div_succ.summable_sq).mul_left (g ^ 2)
    refine h1.congr fun t ↦ ?_
    dsimp only [γ]
    ring
  -- Step A: Robbins–Siegmund almost-sure convergence `zr t ω → 0`
  have hzr_tendsto : ∀ᵐ ω ∂P, Tendsto (fun t ↦ zr t ω) atTop (𝓝 0) := by
    let V : ℕ → Ω → ℝ := fun t ω ↦ ‖zr t ω‖ ^ 2
    let a : ℕ → Ω → ℝ := fun t _ ↦ 2 * Γ.muF * γ t
    let c : ℕ → Ω → ℝ := fun t ω ↦ (γ t) ^ 2 * (C₁ * ‖Z t ω‖ ^ 2 + C₂ + δ ^ 2 * C_bias)
    have hV_adp : StronglyAdapted ℱ V := fun t ↦ (hzr_adp t).norm.pow 2
    have ha_adp : StronglyAdapted ℱ a := fun _ ↦ stronglyMeasurable_const
    have hc_adp : StronglyAdapted ℱ c := fun t ↦
      ((((hadp t).norm.pow 2).const_mul C₁).add stronglyMeasurable_const |>.add
        stronglyMeasurable_const).const_mul ((γ t) ^ 2)
    have hV_int : ∀ t, Integrable (V t) P := fun t ↦ (hzr_lp t).norm.integrable_sq
    have hV_nn : ∀ t, 0 ≤ᵐ[P] V t := fun t ↦ ae_of_all _ fun ω ↦ sq_nonneg _
    have ha_nn : ∀ t, 0 ≤ᵐ[P] a t := fun t ↦ ae_of_all _ fun _ ↦ by
      have : 0 < γ t := div_pos hg (by positivity)
      positivity
    have hc_nn : ∀ t, 0 ≤ᵐ[P] c t := fun t ↦ ae_of_all _ fun ω ↦ by
      have : 0 ≤ C₁ * ‖Z t ω‖ ^ 2 + C₂ + δ ^ 2 * C_bias := by positivity
      positivity
    have hcond_V : ∀ t, P[V (t + 1) | ℱ t] ≤ᵐ[P]
        fun ω ↦ (1 - a t ω) * V t ω + 0 + c t ω := by
      intro t
      have hγ_pos : 0 < γ t := div_pos hg (by positivity)
      let fcross : PrimalDualSpace n d m × NoiseSpace n d m → ℝ := fun p ↦
        ⟪Pr (gradEst Γ σ δ p.1 p.2 - Γ.gapGrad p.1), Pr (p.1 - z_star)⟫_ℝ
      have hfcross_cont : Continuous fcross :=
        (Pr.continuous.comp ((gradEst_continuous Γ σ δ).sub
          ((gapGrad_continuous Γ).comp continuous_fst))).inner
          (Pr.continuous.comp (continuous_fst.sub continuous_const))
      have hPr_ξ_lp : MemLp (fun ω ↦ Pr (ξ_diff t ω)) 2 P :=
        memLp_two_comp_clm Pr (hξ_lp t)
      have hcross_int : Integrable (fun ω ↦ fcross (Z t ω, W t ω)) P :=
        integrable_inner_of_memLp_two hPr_ξ_lp (hzr_lp t)
      have hce_cross : P[fun ω ↦ fcross (Z t ω, W t ω) | ℱ t] =ᵐ[P] fun _ ↦ 0 := by
        have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
          (f := fcross) (ℱ.le t) (hadp t).measurable (hW_meas t) (hW_ind t)
          hfcross_cont.stronglyMeasurable hcross_int
        filter_upwards [hce] with ω hω
        rw [hω, (hW_law t).map_eq]
        dsimp only [fcross]
        have hint_w : Integrable (fun w ↦ gradEst Γ σ δ (Z t ω) w - Γ.gapGrad (Z t ω))
            (noiseMeasure n d m) :=
          (integrable_gradEst_noise Γ hStand.1 hσ hδ (Z t ω)).sub (integrable_const _)
        let hL : ContinuousLinearMap (RingHom.id ℝ)
            (PrimalDualSpace n d m) ℝ :=
          (innerSL ℝ (Pr (Z t ω - z_star))).comp Pr
        have hcomm := hL.integral_comp_comm hint_w
        have hL_app : ∀ v, hL v = ⟪Pr v, Pr (Z t ω - z_star)⟫_ℝ := fun v ↦ by
          dsimp only [hL]
          rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
        have hint_eq :
            (∫ w, ⟪Pr (gradEst Γ σ δ (Z t ω) w - Γ.gapGrad (Z t ω)),
              Pr (Z t ω - z_star)⟫_ℝ ∂(noiseMeasure n d m)) =
              ∫ w, hL (gradEst Γ σ δ (Z t ω) w - Γ.gapGrad (Z t ω)) ∂(noiseMeasure n d m) :=
          integral_congr_ae (ae_of_all _ fun w ↦ (hL_app _).symm)
        rw [hint_eq, hcomm, integral_sub (integrable_gradEst_noise Γ hStand.1 hσ hδ (Z t ω))
          (integrable_const _), integral_gradEst Γ hStand.1 hσ hδ (Z t ω),
          integral_const, probReal_univ, one_smul, sub_self, map_zero]
      have hPr_grad_eq : ∀ ω, H (zr t ω) + Pr (ξ_diff t ω) =
          Pr (gradEst Γ σ δ (Z t ω) (W t ω)) := by
        intro ω
        have hPrH : Pr (H (zr t ω)) = H (zr t ω) :=
          Submodule.starProjection_eq_self_iff.mpr ⟨zr t ω, rfl⟩
        have h1 : Pr (ξ_diff t ω) = Pr (gradEst Γ σ δ (Z t ω) (W t ω)) - H (zr t ω) := by
          dsimp only [ξ_diff]
          rw [hgrad_eq (Z t ω), map_sub, hPrH]
        rw [h1, add_sub_cancel]
      have hsq_le_grad : ∀ ω, ‖H (zr t ω) + Pr (ξ_diff t ω)‖ ^ 2 ≤
          ‖gradEst Γ σ δ (Z t ω) (W t ω)‖ ^ 2 := by
        intro ω
        rw [hPr_grad_eq ω]
        exact starProjection_range_norm_sq_le Γ _
      have hpoint_V : ∀ ω, V (t + 1) ω ≤
          V t ω - (2 * γ t) * ⟪H (zr t ω), zr t ω⟫_ℝ -
            (2 * γ t) * fcross (Z t ω, W t ω) +
            (γ t) ^ 2 * ‖gradEst Γ σ δ (Z t ω) (W t ω)‖ ^ 2 := by
        intro ω
        dsimp only [V, fcross]
        rw [hzr_succ t ω, norm_sub_sq_real, inner_smul_right, inner_add_right,
          real_inner_comm (zr t ω) (H (zr t ω)), real_inner_comm (zr t ω),
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_pos.le, mul_pow]
        have hsq := mul_le_mul_of_nonneg_left (hsq_le_grad ω) (sq_nonneg (γ t))
        linarith
      have hgrad_sq_int : Integrable (fun ω ↦ ‖gradEst Γ σ δ (Z t ω) (W t ω)‖ ^ 2) P :=
        (memLp_two_gradEst_comp Γ hStand.1 hσ hδ (ℱ.le t)
          (hadp t).measurable (hlp t) (hW_meas t) (hW_ind t) (hW_law t)).norm.integrable_sq
      have hH_zr_int : Integrable (fun ω ↦ ⟪H (zr t ω), zr t ω⟫_ℝ) P :=
        integrable_inner_of_memLp_two (memLp_two_comp_clm HCL (hzr_lp t)) (hzr_lp t)
      have hrhs_int : Integrable (fun ω ↦
          V t ω - (2 * γ t) * ⟪H (zr t ω), zr t ω⟫_ℝ -
            (2 * γ t) * fcross (Z t ω, W t ω) +
            (γ t) ^ 2 * ‖gradEst Γ σ δ (Z t ω) (W t ω)‖ ^ 2) P :=
        (((hV_int t).sub (hH_zr_int.const_mul _)).sub (hcross_int.const_mul _)).add
          (hgrad_sq_int.const_mul _)
      have hce_m := condExp_mono (m := ℱ t) (hV_int (t + 1)) hrhs_int (ae_of_all _ hpoint_V)
      have hce_l1 := condExp_add
        (((hV_int t).sub (hH_zr_int.const_mul (2 * γ t))).sub (hcross_int.const_mul (2 * γ t)))
        (hgrad_sq_int.const_mul ((γ t) ^ 2)) (ℱ t)
      have hce_l2 := condExp_sub
        ((hV_int t).sub (hH_zr_int.const_mul (2 * γ t)))
        (hcross_int.const_mul (2 * γ t)) (ℱ t)
      have hce_l3 := condExp_sub (hV_int t) (hH_zr_int.const_mul (2 * γ t)) (ℱ t)
      have hce_s1 := condExp_smul (μ := P) (2 * γ t) (fun ω ↦ ⟪H (zr t ω), zr t ω⟫_ℝ) (ℱ t)
      have hce_s2 := condExp_smul (μ := P) (2 * γ t) (fun ω ↦ fcross (Z t ω, W t ω)) (ℱ t)
      have hce_s3 := condExp_smul (μ := P) ((γ t) ^ 2)
        (fun ω ↦ ‖gradEst Γ σ δ (Z t ω) (W t ω)‖ ^ 2) (ℱ t)
      have hce_V : P[V t | ℱ t] = V t :=
        condExp_of_stronglyMeasurable (ℱ.le t) (hV_adp t) (hV_int t)
      have hce_H : P[fun ω ↦ ⟪H (zr t ω), zr t ω⟫_ℝ | ℱ t] =
          fun ω ↦ ⟪H (zr t ω), zr t ω⟫_ℝ :=
        condExp_of_stronglyMeasurable (ℱ.le t)
          (((HCL.continuous.comp (Pr.continuous.comp (continuous_id.sub continuous_const))).inner
            (Pr.continuous.comp
              (continuous_id.sub continuous_const))).stronglyMeasurable.comp_measurable
            (hadp t).measurable) hH_zr_int
      have hce_g2 : P[fun ω ↦ ‖gradEst Γ σ δ (Z t ω) (W t ω)‖ ^ 2 | ℱ t] =ᵐ[P]
          fun ω ↦ ∫ w, ‖gradEst Γ σ δ (Z t ω) w‖ ^ 2 ∂(noiseMeasure n d m) :=
        condExp_norm_sq_gradEst_ae_eq Γ hStand.1 hσ hδ (ℱ.le t)
          (hadp t).measurable (hlp t) (hW_meas t) (hW_ind t) (hW_law t)
      filter_upwards [hce_m, hce_l1, hce_l2, hce_l3, hce_s1, hce_s2, hce_s3, hce_cross, hce_g2]
        with ω hm hl1 hl2 hl3 hs1 hs2 hs3 hcr hg2
      simp only [Pi.add_apply, Pi.sub_apply] at hl1 hl2 hl3
      change P[fun ω' ↦ (2 * γ t) * ⟪H (zr t ω'), zr t ω'⟫_ℝ | ℱ t] ω =
        (2 * γ t) * P[fun ω' ↦ ⟪H (zr t ω'), zr t ω'⟫_ℝ | ℱ t] ω at hs1
      change P[fun ω' ↦ (2 * γ t) * fcross (Z t ω', W t ω') | ℱ t] ω =
        (2 * γ t) * P[fun ω' ↦ fcross (Z t ω', W t ω') | ℱ t] ω at hs2
      change P[fun ω' ↦ (γ t) ^ 2 * ‖gradEst Γ σ δ (Z t ω') (W t ω')‖ ^ 2 | ℱ t] ω =
        (γ t) ^ 2 * P[fun ω' ↦ ‖gradEst Γ σ δ (Z t ω') (W t ω')‖ ^ 2 | ℱ t] ω at hs3
      have hm1 := hm.trans_eq hl1
      rw [hl2, hl3, hs1, hs2, hs3, hce_V, hce_H, hcr, hg2] at hm1
      have hm := hm1
      have hspec := Γ.inner_gapHessian_ge_muF_mul_norm_sq_of_mem_range
        (Submodule.starProjection_apply_mem (LinearMap.range H) (Z t ω - z_star))
      rw [real_inner_comm] at hspec
      have hspec_mul : a t ω * V t ω ≤ (2 * γ t) * ⟪H (zr t ω), zr t ω⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left hspec (mul_nonneg zero_le_two hγ_pos.le)
        dsimp only [a, V, zr, H]
        linarith [show 2 * γ t * (Γ.muF * ‖Pr (Z t ω - z_star)‖ ^ 2) =
          2 * Γ.muF * γ t * ‖Pr (Z t ω - z_star)‖ ^ 2 by ring]
      have hquad_mul : (γ t) ^ 2 * ∫ w, ‖gradEst Γ σ δ (Z t ω) w‖ ^ 2 ∂(noiseMeasure n d m) ≤
          c t ω :=
        mul_le_mul_of_nonneg_left (hquad_le (Z t ω)) (sq_nonneg (γ t))
      dsimp only [V] at hm ⊢
      linarith
    have ha_ns : ∀ᵐ ω ∂P, ¬ Summable (fun t ↦ a t ω) := by
      refine ae_of_all _ fun ω hsum ↦ ?_
      have h1 := hsum.mul_left (1 / (2 * Γ.muF * g))
      have h2 : (fun t : ℕ ↦ (1 / (2 * Γ.muF * g)) * a t ω) = fun t : ℕ ↦ 1 / ((t : ℝ) + 1) := by
        ext t
        dsimp only [a, γ]
        field_simp [hmu.ne', hg.ne']
      rw [h2] at h1
      exact isRobbinsMonroStepSize_one_div_succ.not_summable h1
    have hc_sum : ∀ᵐ ω ∂P, Summable (fun t ↦ c t ω) := by
      filter_upwards [hbdd] with ω ⟨B, hB⟩
      let B' := max B 0
      refine Summable.of_nonneg_of_le
        (fun t ↦ by
          have : 0 ≤ C₁ * ‖Z t ω‖ ^ 2 + C₂ + δ ^ 2 * C_bias := by positivity
          positivity)
        (fun t ↦ ?_)
        (hγ_sq_sum.mul_right (C₁ * B' ^ 2 + C₂ + δ ^ 2 * C_bias))
      have hZt_le : ‖Z t ω‖ ^ 2 ≤ B' ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hB t).trans (le_max_left B 0)) 2
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg (γ t))
    have hV_lim := robbinsSiegmund_tendsto_zero hV_adp ha_adp (stronglyAdapted_zero ℝ ℱ) hc_adp
      hV_int hV_nn ha_nn (fun _ ↦ EventuallyLE.rfl) hc_nn hcond_V ha_ns
      (ae_of_all _ fun _ ↦ summable_zero) hc_sum
    filter_upwards [hV_lim] with ω hω
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := hω.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (zr t ω))
  -- Step B: Hilbert-space martingale-difference series convergence `zk t ω → zk_inf`
  have hzk_tendsto : ∀ᵐ ω ∂P, ∃ zk_inf ∈ LinearMap.ker H,
      Tendsto (fun t ↦ zk t ω) atTop (𝓝 zk_inf) := by
    let η_mart : ℕ → Ω → PrimalDualSpace n d m := fun t ω ↦ Pk (ξ_diff t ω)
    have hη_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η_mart t) := fun t ↦ by
      have hZ_next : Measurable[ℱ (t + 1)] (Z t) :=
        (hadp t).measurable.mono (ℱ.mono (Nat.le_succ t)) le_rfl
      have hgrad_next : Measurable[ℱ (t + 1)] (fun ω ↦ gradEst Γ σ δ (Z t ω) (W t ω)) :=
        measurable_gradEst_comp Γ σ δ hZ_next (hW_adp t)
      have hgapGrad_next : Measurable[ℱ (t + 1)] (fun ω ↦ Γ.gapGrad (Z t ω)) :=
        (gapGrad_continuous Γ).measurable.comp hZ_next
      exact Pk.continuous.stronglyMeasurable.comp_measurable (hgrad_next.sub hgapGrad_next)
    have hη_lp : ∀ t, MemLp (η_mart t) 2 P := fun t ↦
      memLp_two_comp_clm Pk (hξ_lp t)
    have hη_md : IsMartingaleDifference η_mart ℱ P := by
      refine isMartingaleDifference_iff.mpr ⟨hη_meas,
        fun t ↦ (hη_lp t).integrable one_le_two, fun t ↦ ?_⟩
      let fmd : PrimalDualSpace n d m × NoiseSpace n d m → PrimalDualSpace n d m :=
        fun p ↦ Pk (gradEst Γ σ δ p.1 p.2 - Γ.gapGrad p.1)
      have hfmd_cont : Continuous fmd :=
        Pk.continuous.comp ((gradEst_continuous Γ σ δ).sub
          ((gapGrad_continuous Γ).comp continuous_fst))
      have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
        (f := fmd) (ℱ.le t) (hadp t).measurable (hW_meas t) (hW_ind t)
        hfmd_cont.stronglyMeasurable ((hη_lp t).integrable one_le_two)
      filter_upwards [hce] with ω hω
      rw [hω, (hW_law t).map_eq]
      dsimp only [fmd]
      have hint_w : Integrable (fun w ↦ gradEst Γ σ δ (Z t ω) w - Γ.gapGrad (Z t ω))
          (noiseMeasure n d m) :=
        (integrable_gradEst_noise Γ hStand.1 hσ hδ (Z t ω)).sub (integrable_const _)
      rw [Pk.integral_comp_comm hint_w,
        integral_sub (integrable_gradEst_noise Γ hStand.1 hσ hδ (Z t ω)) (integrable_const _),
        integral_gradEst Γ hStand.1 hσ hδ (Z t ω), integral_const, probReal_univ, one_smul,
        sub_self, map_zero]
      rfl
    have hη_ce_bdd : ∀ t, P[fun ω ↦ ‖η_mart t ω‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun ω ↦ 2 * (C₁ * ‖Z t ω‖ ^ 2 + C₂ + δ ^ 2 * C_bias) +
          2 * (2 * ‖HCL‖ ^ 2 * ‖Z t ω‖ ^ 2 + 2 * ‖b₀‖ ^ 2) := by
      intro t
      have hce := condExp_norm_sq_starProjection_ker_sub_ae_le Γ hStand.1 hσ hδ
        hadp hlp hW_meas hW_ind hW_law t
      filter_upwards [hce] with ω hω
      have hquad_z := hquad_le (Z t ω)
      dsimp only [η_mart, ξ_diff, Z, Pk, HCL, b₀, H] at hω ⊢
      linarith
    have hseries := martingaleSeries_ae_converges_of_ae_bdd_condSecondMoment
      hη_md hη_lp hγ_sq_sum (by
        filter_upwards [hbdd, ae_all_iff.mpr hη_ce_bdd] with ω ⟨B, hB⟩ hceω
        let B' := max B 0
        refine ⟨2 * (C₁ * B' ^ 2 + C₂ + δ ^ 2 * C_bias) +
          2 * (2 * ‖HCL‖ ^ 2 * B' ^ 2 + 2 * ‖b₀‖ ^ 2), fun t ↦ ?_⟩
        have hZt_le : ‖Z t ω‖ ^ 2 ≤ B' ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hB t).trans (le_max_left B 0)) 2
        exact (hceω t).trans (by gcongr))
    have hzk_tele : ∀ N ω, zk N ω = zk 0 ω - ∑ t ∈ Finset.range N, γ t • η_mart t ω := by
      intro N ω
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ← ih, hzk_succ N ω]
    have hker_closed : IsClosed (LinearMap.ker H : Set (PrimalDualSpace n d m)) :=
      Submodule.isClosed_of_finiteDimensional (LinearMap.ker H)
    filter_upwards [hseries] with ω ⟨s, hs⟩
    have hlim : Tendsto (fun N ↦ zk N ω) atTop (𝓝 (zk 0 ω - s)) :=
      (tendsto_const_nhds.sub hs).congr fun N ↦ (hzk_tele N ω).symm
    refine ⟨zk 0 ω - s, ?_, hlim⟩
    exact hker_closed.mem_of_tendsto hlim (Eventually.of_forall fun N ↦
      Submodule.starProjection_apply_mem (LinearMap.ker H) (Z N ω - z_star))
  -- Step C: Combine `zr` and `zk` limits
  have hz_all : ∀ᵐ ω ∂P, ∃ z_inf : PrimalDualSpace n d m,
      Tendsto (fun t ↦ Z t ω) atTop (𝓝 z_inf) ∧ Γ.gap z_inf = 0 := by
    filter_upwards [hzr_tendsto, hzk_tendsto] with ω hzrω ⟨zk_inf, hzk_mem, hzkω⟩
    refine ⟨z_star + zk_inf, ?_, ?_⟩
    · have hdecomp : ∀ t, Z t ω = z_star + (zr t ω + zk t ω) := by
        intro t
        have := Γ.starProjection_range_add_ker_gapHessian_apply (Z t ω - z_star)
        dsimp only [zr, zk, Pr, Pk, H]
        rw [this]
        abel_nf
      have hsum : Tendsto (fun t ↦ z_star + (zr t ω + zk t ω)) atTop
          (𝓝 (z_star + (0 + zk_inf))) :=
        tendsto_const_nhds.add (hzrω.add hzkω)
      rw [zero_add] at hsum
      exact hsum.congr fun t ↦ (hdecomp t).symm
    · rw [Γ.gap_add_mem_ker z_star hzk_mem, hgap_star]
  refine ⟨hz_all, ?_⟩
  have hprimal_cont : Continuous (primalPart : PrimalDualSpace n d m → ActionSpace n d) :=
    (WithLp.linearEquiv 2 ℝ
      (Fin n × Fin d → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_pi fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl p)).continuous)
  filter_upwards [hz_all] with ω ⟨z_inf, hzω, hgap0⟩
  refine ⟨primalPart z_inf, ?_, ?_⟩
  · exact hprimal_cont.continuousAt.tendsto.comp hzω
  · rw [Γ.isGNE_iff_exists_gap_eq_zero hStand]
    refine ⟨dualPart z_inf, ?_⟩
    simpa only [mkPrimalDual_primalPart_dualPart] using hgap0

/-! ### Part 6: Counterexample to the Second-Moment Gap Bound `\eqref{eq:lem}` (`main.tex:546`) -/

private def secondMomentCounterexampleGame : QuadraticGNEGame 2 1 (fun _ ↦ 0) where
  Q := fun i ↦ if i = 0 then
      Matrix.of (fun p q ↦ if p = q then (if p.1 = 0 then (1 : ℝ) else 2) else 0)
    else 0
  r := fun _ ↦ 0
  k := fun _ ↦ 0
  A := fun _ ↦ 0
  b := fun _ ↦ 0

private noncomputable def secondMomentCounterexampleAction (s : ℝ) : ActionSpace 2 1 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then 0 else s

private noncomputable def secondMomentCounterexampleRay (s : ℝ) :
    PrimalDualSpace 2 1 (fun _ ↦ 0) :=
  mkPrimalDual (secondMomentCounterexampleAction s) 0

private lemma isSymm_secondMomentCounterexampleGame :
    ∀ i : Fin 2, (secondMomentCounterexampleGame.Q i).IsSymm := by
  intro i
  fin_cases i
  · ext p q
    by_cases hpq : p = q
    · subst hpq; rfl
    · simp [secondMomentCounterexampleGame, hpq, Ne.symm hpq]
  · ext p q
    simp [secondMomentCounterexampleGame]

private lemma isStandingGame_secondMomentCounterexampleGame :
    secondMomentCounterexampleGame.IsStandingGame := by
  rw [secondMomentCounterexampleGame.isStandingGame_iff_posSemidef
    isSymm_secondMomentCounterexampleGame, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b; fin_cases a; fin_cases b; simp [secondMomentCounterexampleGame]
    · simpa [secondMomentCounterexampleGame, dotProduct, Matrix.mulVec] using mul_self_nonneg (v 0)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b; fin_cases a; fin_cases b; simp [secondMomentCounterexampleGame]
    · simp [secondMomentCounterexampleGame, dotProduct, Matrix.mulVec]

private lemma gap_secondMomentCounterexampleRay (s : ℝ) :
    secondMomentCounterexampleGame.gap (secondMomentCounterexampleRay s) = 0 := by
  rw [secondMomentCounterexampleGame.gap_eq_zero_iff_isKKT,
    secondMomentCounterexampleGame.isKKT_def]
  intro i
  fin_cases i
  · refine ⟨?_, by ext l; exact Fin.elim0 l⟩
    ext a
    fin_cases a
    simp [secondMomentCounterexampleGame, secondMomentCounterexampleRay,
      secondMomentCounterexampleAction, QuadraticGNEGame.gradLagrangianBlock_def,
      QuadraticGNEGame.gradCostBlock_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine ⟨?_, by ext l; exact Fin.elim0 l⟩
    ext a
    fin_cases a
    simp [secondMomentCounterexampleGame, secondMomentCounterexampleRay,
      secondMomentCounterexampleAction, QuadraticGNEGame.gradLagrangianBlock_def,
      QuadraticGNEGame.gradCostBlock_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma muF_secondMomentCounterexampleGame :
    secondMomentCounterexampleGame.muF = 2 := by
  let M := secondMomentCounterexampleGame.stackedMatrix
  let T := M.toEuclideanLin
  have hM_entry : ∀ row col,
      M row col = if row = Sum.inl (0, 0) ∧ col = Sum.inl (0, 0) then 1 else 0 := by
    intro row col
    cases row with
    | inr q => exact Fin.elim0 q.2
    | inl p =>
      cases col with
      | inr q => exact Fin.elim0 q.2
      | inl q =>
        rcases p with ⟨i, a⟩
        rcases q with ⟨j, b⟩
        revert i j a b
        simp only [Fin.forall_fin_two, Fin.forall_fin_one]
        norm_num [M, secondMomentCounterexampleGame, QuadraticGNEGame.stackedMatrix_def]
  have hM_ne : M ≠ 0 := by
    intro h0
    have h1 : M (Sum.inl (0, 0)) (Sum.inl (0, 0)) = 0 := by rw [h0]; rfl
    rw [hM_entry] at h1
    norm_num at h1
  have hM_symm : Mᵀ = M := by
    ext row col
    rw [Matrix.transpose_apply, hM_entry, hM_entry]
    by_cases hr : row = Sum.inl (0, 0) <;> by_cases hc : col = Sum.inl (0, 0) <;> simp [hr, hc]
  have hM_idem : M * M = M := by
    ext row col
    rw [Matrix.mul_apply, hM_entry, Finset.sum_eq_single (Sum.inl (0, 0))]
    · rw [hM_entry, hM_entry]
      by_cases hr : row = Sum.inl (0, 0) <;> by_cases hc : col = Sum.inl (0, 0) <;> simp [hr, hc]
    · intro k _ hk
      rw [hM_entry row k, hM_entry k col]; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hpos := smallestPosSingularValue_pos_of_ne_zero hM_ne
  set r := Module.finrank ℝ (LinearMap.range T)
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h0 : smallestPosSingularValue M = 0 := by simp [smallestPosSingularValue_def, T, r, hr0]
    linarith
  have hr_le : r ≤ Module.finrank ℝ (PrimalDualSpace 2 1 (fun _ ↦ 0)) :=
    Submodule.finrank_le (LinearMap.range T)
  let idx : Fin (Module.finrank ℝ (PrimalDualSpace 2 1 (fun _ ↦ 0))) :=
    ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hr_ne) Nat.one_pos) hr_le⟩
  let S := T.adjoint ∘ₗ T
  have hS_pos : S.IsPositive := T.isPositive_adjoint_comp_self
  have hadj_T : T.adjoint = T := by
    have hct : Mᴴ = M := by
      have : Mᴴ = Mᵀ := by ext; simp
      rw [this, hM_symm]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]
  have hS_idem : ∀ v, S (S v) = S v := by
    intro v
    have hTT : ∀ u, T (T u) = T u := fun u ↦ by
      ext k
      simp only [T, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hM_idem]
    change T.adjoint (T (T.adjoint (T v))) = T.adjoint (T v)
    rw [hadj_T, hTT, hTT]
  set b := hS_pos.isSymmetric.eigenvectorBasis rfl
  set eig := hS_pos.isSymmetric.eigenvalues rfl
  have hsq_sv : T.singularValues (r - 1) ^ 2 = eig idx := T.sq_singularValues_fin rfl idx
  have hb_idx : (b.repr (b idx)).ofLp idx = 1 := by simp [b]
  have hrepr1 := hS_pos.isSymmetric.eigenvectorBasis_apply_self_apply rfl (b idx) idx
  have hrepr2 := hS_pos.isSymmetric.eigenvectorBasis_apply_self_apply rfl (S (b idx)) idx
  change (b.repr (S (b idx))).ofLp idx = eig idx * (b.repr (b idx)).ofLp idx at hrepr1
  change (b.repr (S (S (b idx)))).ofLp idx = eig idx * (b.repr (S (b idx))).ofLp idx at hrepr2
  rw [hS_idem (b idx), hrepr1, hb_idx, mul_one] at hrepr2
  have hsv_eq : smallestPosSingularValue M = T.singularValues (r - 1) := by
    simp [smallestPosSingularValue_def, T, r, hr_ne]
  have heig_pos : 0 < eig idx := by
    rw [← hsq_sv, ← hsv_eq]
    exact sq_pos_of_pos hpos
  have heig_one : eig idx = 1 := by nlinarith
  rw [QuadraticGNEGame.muF_def, hsv_eq, hsq_sv, heig_one]
  ring

private lemma measurePreserving_coord_pair_actionSpace21 :
    MeasurePreserving (fun u : ActionSpace 2 1 ↦ (u (0, 0), u (1, 0)))
      (stdGaussian (ActionSpace 2 1)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hmp_toLp : MeasurePreserving (toLp 2 : (Fin 2 × Fin 1 → ℝ) → ActionSpace 2 1)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (stdGaussian (ActionSpace 2 1)) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hmp_pair : MeasurePreserving
      (fun x : Fin 2 × Fin 1 → ℝ ↦ (x (0, 0), x (1, 0)))
      (Measure.pi fun _ ↦ gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 × Fin 1 ↦ gaussianReal 0 1)
      (by decide : ((0 : Fin 2), (0 : Fin 1)) ≠ (1, 0))
  have hcont : Continuous (fun u : ActionSpace 2 1 ↦ (u (0, 0), u (1, 0))) :=
    ((continuous_apply (0, 0)).comp (PiLp.continuous_ofLp 2 _)).prodMk
      ((continuous_apply (1, 0)).comp (PiLp.continuous_ofLp 2 _))
  refine ⟨hcont.measurable, ?_⟩
  rw [← hmp_toLp.map_eq, Measure.map_map hcont.measurable hmp_toLp.measurable]
  exact hmp_pair.map_eq

private lemma integral_coord_pair_actionSpace21 {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫ u : ActionSpace 2 1, f (u (0, 0)) * g (u (1, 0)) ∂(stdGaussian (ActionSpace 2 1)) =
      (∫ x, f x ∂gaussianReal 0 1) * (∫ y, g y ∂gaussianReal 0 1) := by
  have hmp := measurePreserving_coord_pair_actionSpace21
  have hfg : Measurable (fun q : ℝ × ℝ ↦ f q.1 * g q.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hmap := integral_map hmp.aemeasurable hfg.aestronglyMeasurable
  rw [hmp.map_eq, integral_prod_mul] at hmap
  exact hmap.symm

private lemma integrable_coord_pair_actionSpace21 {f g : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun u : ActionSpace 2 1 ↦ f (u (0, 0)) * g (u (1, 0)))
      (stdGaussian (ActionSpace 2 1)) :=
  memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr (hf.mul_prod hg)).comp_measurePreserving
      measurePreserving_coord_pair_actionSpace21)

private lemma mainXBlock_secondMomentCounterexample_eq (s : ℝ)
    (w : NoiseSpace 2 1 (fun _ ↦ 0)) :
    mainXBlock secondMomentCounterexampleGame (secondMomentCounterexampleRay s) w 1 0 =
      2 * s * w.2 (1, 0) * (w.1.1 (0, 0) * w.2 (0, 0) + 2 * w.1.1 (1, 0) * w.2 (1, 0)) *
        ((w.2 (0, 0)) ^ 2 - 1) * w.1.1 (1, 0) := by
  have hgrad0 :
      ⟪secondMomentCounterexampleGame.gradLagrangian 0
          (primalPart (secondMomentCounterexampleRay s))
          (dualBlock (dualPart (secondMomentCounterexampleRay s)) 0), w.2⟫_ℝ =
        2 * s * w.2 (1, 0) := by
    simp [secondMomentCounterexampleGame, secondMomentCounterexampleRay,
      secondMomentCounterexampleAction, QuadraticGNEGame.gradLagrangian_def,
      PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct]
    ring
  have hgrad1 :
      ⟪secondMomentCounterexampleGame.gradLagrangian 1
          (primalPart (secondMomentCounterexampleRay s))
          (dualBlock (dualPart (secondMomentCounterexampleRay s)) 1), w.2⟫_ℝ = 0 := by
    simp [secondMomentCounterexampleGame, QuadraticGNEGame.gradLagrangian_def]
  have hshift0 :
      ⟪shiftGradVec secondMomentCounterexampleGame w.1 0, w.2⟫_ℝ =
        w.1.1 (0, 0) * w.2 (0, 0) + 2 * w.1.1 (1, 0) * w.2 (1, 0) := by
    simp [secondMomentCounterexampleGame, shiftGradVec_def, PiLp.inner_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    ring
  have hbn0 : blockNormSq (0 : Fin 2) w.2 = (w.2 (0, 0)) ^ 2 := by
    simp [blockNormSq_def]
  have hcg : ∀ j : Fin 2,
      constraintGradVec secondMomentCounterexampleGame
        (primalPart (secondMomentCounterexampleRay s)) j = 0 := by
    intro j
    simp [secondMomentCounterexampleGame, constraintGradVec_def,
      QuadraticGNEGame.constraintResidual_def]
  rw [mainXBlock_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, hgrad0, hgrad1,
    hshift0, hbn0, hcg, inner_zero_left, add_zero, zero_mul, Nat.cast_one, playerBlock_apply]

private lemma integral_fun_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

private lemma integral_fun_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x, (f₁ x - f₂ x + f₃ x) ∂μ = (∫ x, f₁ x ∂μ) - (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x - f₂ x) μ := h₁.sub h₂
  rw [integral_add h12 h₃, integral_sub h₁ h₂]

private lemma integral_norm_sq_mainXBlock_secondMomentCounterexample (s : ℝ) :
    ∫ w, ‖mainXBlock secondMomentCounterexampleGame
        (secondMomentCounterexampleRay s) w 1‖ ^ 2 ∂(noiseMeasure 2 1 (fun _ ↦ 0)) =
      328 * s ^ 2 := by
  have hm_int : Integrable
      (fun w : NoiseSpace 2 1 (fun _ ↦ 0) ↦
        ‖mainXBlock secondMomentCounterexampleGame (secondMomentCounterexampleRay s) w 1‖ ^ 2)
      (noiseMeasure 2 1 (fun _ ↦ 0)) :=
    (memLp_mainXBlock secondMomentCounterexampleGame (secondMomentCounterexampleRay s) 1
      ENNReal.ofNat_ne_top).norm.integrable_sq
  have hnorm1 : ∀ w : NoiseSpace 2 1 (fun _ ↦ 0),
      ‖mainXBlock secondMomentCounterexampleGame (secondMomentCounterexampleRay s) w 1‖ ^ 2 =
        (mainXBlock secondMomentCounterexampleGame (secondMomentCounterexampleRay s) w 1 0) ^ 2 :=
    fun w ↦ by simp [EuclideanSpace.norm_sq_eq]
  have hm2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hm6 : ∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3
    norm_num [Nat.doubleFactorial] at h ⊢
    exact h
  have hm1 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp [integral_id_gaussianReal]
  have hp1 := show Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hp2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hp3 := TauCeti.integrable_pow_gaussianReal 0 1 3
  have hp4 := TauCeti.integrable_pow_gaussianReal 0 1 4
  have hp6 := TauCeti.integrable_pow_gaussianReal 0 1 6
  have hξ_int : ∀ η : ActionSpace 2 1,
      ∫ ξ : ActionSpace 2 1,
        ((ξ (0, 0) * η (0, 0) + 2 * ξ (1, 0) * η (1, 0)) * ξ (1, 0)) ^ 2
          ∂(stdGaussian (ActionSpace 2 1)) =
        (η (0, 0)) ^ 2 + 12 * (η (1, 0)) ^ 2 := by
    intro η
    have ht1 := integrable_coord_pair_actionSpace21 hp2 hp2
    have ht2 := integrable_coord_pair_actionSpace21 hp1 hp3
    have ht3 := integrable_coord_pair_actionSpace21 (integrable_const (1 : ℝ)) hp4
    have hexp : (fun ξ : ActionSpace 2 1 ↦
        ((ξ (0, 0) * η (0, 0) + 2 * ξ (1, 0) * η (1, 0)) * ξ (1, 0)) ^ 2) =
        fun ξ ↦ ((η (0, 0)) ^ 2 * ((ξ (0, 0)) ^ 2 * (ξ (1, 0)) ^ 2) +
          (4 * η (0, 0) * η (1, 0)) * (ξ (0, 0) * (ξ (1, 0)) ^ 3)) +
          (4 * (η (1, 0)) ^ 2) * ((1 : ℝ) * (ξ (1, 0)) ^ 4) := by
      ext ξ; ring
    rw [hexp, integral_fun_add3 (ht1.const_mul _) (ht2.const_mul _) (ht3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_coord_pair_actionSpace21 (f := fun x ↦ x ^ 2) (g := fun y ↦ y ^ 2)
        (measurable_id.pow_const 2) (measurable_id.pow_const 2),
      integral_coord_pair_actionSpace21 (f := fun x ↦ x) (g := fun y ↦ y ^ 3)
        measurable_id (measurable_id.pow_const 3),
      integral_coord_pair_actionSpace21 (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ y ^ 4)
        measurable_const (measurable_id.pow_const 4),
      hm2, hm1, hm4, integral_const, probReal_univ]
    ring
  have hpoly1_int : Integrable (fun x : ℝ ↦ x ^ 2 * (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
    ((hp6.sub (hp4.const_mul 2)).add hp2).congr (ae_of_all _ fun x ↦ by simp; ring)
  have hpoly2_int : Integrable (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
    ((hp4.sub (hp2.const_mul 2)).add (integrable_const 1)).congr
      (ae_of_all _ fun x ↦ by simp; ring)
  have hη_p1 : ∫ x : ℝ, x ^ 2 * (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 10 := by
    have hrew : (fun x : ℝ ↦ x ^ 2 * (x ^ 2 - 1) ^ 2) =
        fun x ↦ x ^ 6 - 2 * x ^ 4 + x ^ 2 := by ext x; ring
    rw [hrew, integral_fun_sub_add hp6 (hp4.const_mul 2) hp2,
      integral_const_mul, hm6, hm4, hm2]
    norm_num
  have hη_p2 : ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have hrew : (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) =
        fun x ↦ x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
    rw [hrew, integral_fun_sub_add hp4 (hp2.const_mul 2) (integrable_const 1),
      integral_const_mul, integral_const, probReal_univ, hm4, hm2]
    norm_num
  have hη_int :
      ∫ η : ActionSpace 2 1,
        (4 * s ^ 2 * (η (1, 0)) ^ 2 * ((η (0, 0)) ^ 2 - 1) ^ 2) *
          ((η (0, 0)) ^ 2 + 12 * (η (1, 0)) ^ 2) ∂(stdGaussian (ActionSpace 2 1)) =
        328 * s ^ 2 := by
    have hg1 := integrable_coord_pair_actionSpace21 hpoly1_int hp2
    have hg2 := integrable_coord_pair_actionSpace21 hpoly2_int hp4
    have hexp : (fun η : ActionSpace 2 1 ↦
        (4 * s ^ 2 * (η (1, 0)) ^ 2 * ((η (0, 0)) ^ 2 - 1) ^ 2) *
          ((η (0, 0)) ^ 2 + 12 * (η (1, 0)) ^ 2)) =
        fun η ↦ (4 * s ^ 2) * (((η (0, 0)) ^ 2 * ((η (0, 0)) ^ 2 - 1) ^ 2) * (η (1, 0)) ^ 2 +
          12 * (((η (0, 0)) ^ 2 - 1) ^ 2 * (η (1, 0)) ^ 4)) := by
      ext η; ring
    rw [hexp, integral_const_mul, integral_add hg1 (hg2.const_mul 12), integral_const_mul,
      integral_coord_pair_actionSpace21 (f := fun x ↦ x ^ 2 * (x ^ 2 - 1) ^ 2)
        (g := fun y ↦ y ^ 2)
        ((measurable_id.pow_const 2).mul (((measurable_id.pow_const 2).sub
          measurable_const).pow_const 2)) (measurable_id.pow_const 2),
      integral_coord_pair_actionSpace21 (f := fun x ↦ (x ^ 2 - 1) ^ 2) (g := fun y ↦ y ^ 4)
        (((measurable_id.pow_const 2).sub measurable_const).pow_const 2)
        (measurable_id.pow_const 4),
      hη_p1, hη_p2, hm2, hm4]
    ring
  rw [noiseMeasure_def, integral_prod_symm _ (noiseMeasure_def 2 1 (fun _ ↦ 0) ▸ hm_int)]
  have hinner : ∀ η : ActionSpace 2 1,
      ∫ p : ActionSpace 2 1 × DualSpace (fun _ : Fin 2 ↦ 0),
        ‖mainXBlock secondMomentCounterexampleGame
          (secondMomentCounterexampleRay s) (p, η) 1‖ ^ 2
          ∂((stdGaussian (ActionSpace 2 1)).prod
            (stdGaussian (DualSpace (fun _ : Fin 2 ↦ 0)))) =
        (4 * s ^ 2 * (η (1, 0)) ^ 2 * ((η (0, 0)) ^ 2 - 1) ^ 2) *
          ((η (0, 0)) ^ 2 + 12 * (η (1, 0)) ^ 2) := by
    intro η
    let fξ : ActionSpace 2 1 → ℝ := fun ξ ↦
      (4 * s ^ 2 * (η (1, 0)) ^ 2 * ((η (0, 0)) ^ 2 - 1) ^ 2) *
        (((ξ (0, 0) * η (0, 0) + 2 * ξ (1, 0) * η (1, 0)) * ξ (1, 0)) ^ 2)
    let gD : DualSpace (fun _ : Fin 2 ↦ 0) → ℝ := fun _ ↦ 1
    have hrew : (fun p : ActionSpace 2 1 × DualSpace (fun _ : Fin 2 ↦ 0) ↦
        ‖mainXBlock secondMomentCounterexampleGame
          (secondMomentCounterexampleRay s) (p, η) 1‖ ^ 2) =
        fun p ↦ fξ p.1 * gD p.2 := by
      ext p
      dsimp only [fξ, gD]
      rw [hnorm1 (p, η), mainXBlock_secondMomentCounterexample_eq s (p, η)]
      ring
    rw [hrew, integral_prod_mul fξ gD]
    dsimp only [fξ, gD]
    rw [integral_const_mul, hξ_int η, integral_const, probReal_univ]
    ring
  rw [integral_congr_ae (ae_of_all _ hinner), hη_int]

/-- Counterexample showing that without `ker(G) = ⊥`, the intermediate second-moment gap bound
`E_t[‖ζ(t)‖^2] ≤ M (F(z(t)) + δ^2)` in `\eqref{eq:lem}` (`main.tex:546`) is false even when
`IsStandingGame`, `HasGNE`, and `0 < μ_F` hold: for the 2-player, 1-dimensional game
`Q_0 = diag(1, 2)`, `Q_1 = 0`, `r = 0`, `k = 0`, `A = 0`, `b = 0`, `m = 0`, one has `μ_F = 2`
and `F(z(s)) = 0` for all `s` along `z(s) = mkPrimalDual (0, s) 0`, whereas
`∇_x L_0(0, s) = (0, 2 s)` forces `E[‖gradEst Γ σ δ (z(s)) w‖^2] ≥ 328 s^2 → ∞` as `|s| → ∞`,
refuting `E[‖gradEst Γ σ δ z' w‖^2] ≤ M (F(z') + δ^2)` for every `M > 0`. -/
theorem exists_counterexample_second_moment_gap_bound :
    ∃ (Γ : QuadraticGNEGame 2 1 (fun _ ↦ 0))
      (z : ℝ → PrimalDualSpace 2 1 (fun _ ↦ 0)),
      Γ.IsStandingGame ∧
      Γ.HasGNE ∧
      Γ.muF = 2 ∧
      (∀ s : ℝ, ‖z s‖ = |s|) ∧
      (∀ s : ℝ, Γ.gap (z s) = 0) ∧
      (∀ {σ δ : ℝ}, σ ≠ 0 → δ ≠ 0 → ∀ s : ℝ,
        328 * s ^ 2 ≤ ∫ w, ‖gradEst Γ σ δ (z s) w‖ ^ 2 ∂(noiseMeasure 2 1 (fun _ ↦ 0))) ∧
      (∀ {σ δ : ℝ}, σ ≠ 0 → δ ≠ 0 → ∀ M : ℝ, 0 < M →
        ¬ ∀ z' : PrimalDualSpace 2 1 (fun _ ↦ 0),
          ∫ w, ‖gradEst Γ σ δ z' w‖ ^ 2 ∂(noiseMeasure 2 1 (fun _ ↦ 0)) ≤
            M * (Γ.gap z' + δ ^ 2)) := by
  let Γ := secondMomentCounterexampleGame
  let z := secondMomentCounterexampleRay
  have hStand : Γ.IsStandingGame := isStandingGame_secondMomentCounterexampleGame
  have hExist : Γ.HasGNE :=
    ⟨secondMomentCounterexampleAction 0,
      (Γ.isGNE_iff_exists_gap_eq_zero hStand _).mpr
        ⟨0, gap_secondMomentCounterexampleRay 0⟩⟩
  have hnorm : ∀ s : ℝ, ‖z s‖ = |s| := by
    intro s
    have hsq : ‖z s‖ ^ 2 = |s| ^ 2 := by
      have hsum :
          (∑ i : Fin 2 × Fin 1, (secondMomentCounterexampleAction s).ofLp i ^ 2) +
            ‖(0 : DualSpace (fun _ : Fin 2 ↦ 0))‖ ^ 2 = s ^ 2 := by
        simp [secondMomentCounterexampleAction, Fintype.sum_prod_type, Fin.sum_univ_two]
      dsimp only [z, secondMomentCounterexampleRay]
      rw [norm_sq_mkPrimalDual, EuclideanSpace.real_norm_sq_eq, hsum, sq_abs]
    nlinarith [norm_nonneg (z s), abs_nonneg s]
  have hquad_lb : ∀ {σ δ : ℝ}, σ ≠ 0 → δ ≠ 0 → ∀ s : ℝ,
      328 * s ^ 2 ≤ ∫ w, ‖gradEst Γ σ δ (z s) w‖ ^ 2 ∂(noiseMeasure 2 1 (fun _ ↦ 0)) := by
    intro σ δ hσ hδ s
    have hm_int : Integrable (fun w ↦ ‖mainPart Γ (z s) w‖ ^ 2)
        (noiseMeasure 2 1 (fun _ ↦ 0)) := by
      have hde : (fun w ↦ ‖mainPart Γ (z s) w‖ ^ 2) =
          fun w ↦ (∑ i : Fin 2, ‖mainXBlock Γ (z s) w i‖ ^ 2) +
            ∑ i : Fin 2, ‖mainLamBlock Γ (z s) w i‖ ^ 2 := by
        ext w
        conv_lhs => rw [← mkPrimalDual_primalPart_dualPart (mainPart Γ (z s) w),
          norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock,
          norm_sq_dualSpace_eq_sum_dualBlock]
        simp only [playerBlock_primalPart_mainPart, dualBlock_dualPart_mainPart]
      rw [hde]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
          (memLp_mainXBlock Γ (z s) i ENNReal.ofNat_ne_top).norm.integrable_sq).add
        (integrable_finsetSum Finset.univ fun i _ ↦
          (memLp_mainLamBlock Γ (z s) i ENNReal.ofNat_ne_top).norm.integrable_sq)
    have hm1_int : Integrable (fun w ↦ ‖mainXBlock Γ (z s) w 1‖ ^ 2)
        (noiseMeasure 2 1 (fun _ ↦ 0)) :=
      (memLp_mainXBlock Γ (z s) 1 ENNReal.ofNat_ne_top).norm.integrable_sq
    have hpt_le : ∀ w, ‖mainXBlock Γ (z s) w 1‖ ^ 2 ≤ ‖mainPart Γ (z s) w‖ ^ 2 := by
      intro w
      conv_rhs => rw [← mkPrimalDual_primalPart_dualPart (mainPart Γ (z s) w),
        norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock]
      simp only [playerBlock_primalPart_mainPart, Fin.sum_univ_two]
      linarith [sq_nonneg ‖mainXBlock Γ (z s) w 0‖, sq_nonneg ‖dualPart (mainPart Γ (z s) w)‖]
    have hbias_nn :
        0 ≤ δ ^ 2 * ∫ w, ‖quadBiasPart Γ w‖ ^ 2 ∂(noiseMeasure 2 1 (fun _ ↦ 0)) :=
      mul_nonneg (sq_nonneg δ) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [integral_norm_sq_gradEst Γ isSymm_secondMomentCounterexampleGame hσ hδ (z s),
      ← integral_norm_sq_mainXBlock_secondMomentCounterexample s]
    linarith [integral_mono hm1_int hm_int hpt_le]
  refine ⟨Γ, z, hStand, hExist, muF_secondMomentCounterexampleGame, hnorm,
    gap_secondMomentCounterexampleRay, hquad_lb, ?_⟩
  intro σ δ hσ hδ M hM hforall
  let s₀ : ℝ := Real.sqrt ((M * δ ^ 2 + 1) / 328)
  have hs₀_nn : 0 ≤ (M * δ ^ 2 + 1) / 328 := by positivity
  have hs₀_sq : 328 * s₀ ^ 2 = M * δ ^ 2 + 1 := by
    dsimp only [s₀]
    rw [Real.sq_sqrt hs₀_nn]
    ring
  have h1 := hquad_lb hσ hδ s₀
  have h2 := hforall (z s₀)
  dsimp only [Γ, z] at h2
  rw [hs₀_sq] at h1
  rw [gap_secondMomentCounterexampleRay s₀, zero_add] at h2
  linarith

/-! ### Part 7: Unconditional Theorem 1 (`\label{th:main}`, `main.tex:529–531`) -/

private lemma inner_gapGrad_sub_eq_two_mul_gap (Γ : QuadraticGNEGame n d m)
    {z_star : PrimalDualSpace n d m} (hgap_star : Γ.gap z_star = 0)
    (z : PrimalDualSpace n d m) :
    ⟪Γ.gapGrad z, z - z_star⟫_ℝ = 2 * Γ.gap z := by
  have hGz_star : Γ.stackedMatrix.toEuclideanLin z_star + Γ.stackedOffset = 0 := by
    rw [Γ.gap_eq_norm_sq_stacked] at hgap_star
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgap_star)
  have hexp := Γ.gap_add_eq z (z_star - z)
  have hadd : z + (z_star - z) = z_star := add_sub_cancel z z_star
  have hGdiff : Γ.stackedMatrix.toEuclideanLin (z_star - z) =
      -(Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset) := by
    rw [map_sub]
    calc
      Γ.stackedMatrix.toEuclideanLin z_star - Γ.stackedMatrix.toEuclideanLin z
          = (Γ.stackedMatrix.toEuclideanLin z_star + Γ.stackedOffset) -
              (Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset) := by abel
      _ = -(Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset) := by rw [hGz_star, zero_sub]
  have hnorm_sq : ‖Γ.stackedMatrix.toEuclideanLin (z_star - z)‖ ^ 2 = Γ.gap z := by
    rw [hGdiff, norm_neg, ← Γ.gap_eq_norm_sq_stacked]
  have hinner_neg : ⟪Γ.gapGrad z, z_star - z⟫_ℝ = -⟪Γ.gapGrad z, z - z_star⟫_ℝ := by
    rw [← neg_sub z z_star, inner_neg_right]
  rw [hadd, hgap_star, hnorm_sq, hinner_neg] at hexp
  linarith

private lemma condExp_inner_sub_gradEst_ae_eq [IsProbabilityMeasure P]
    (Γ : QuadraticGNEGame n d m) (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm)
    {z_star : PrimalDualSpace n d m} (hgap_star : Γ.gap z_star = 0)
    {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    {ℱ : Filtration ℕ mΩ} {Z : Ω → PrimalDualSpace n d m} {W : Ω → NoiseSpace n d m}
    (t : ℕ) (hZ_meas : Measurable[ℱ t] Z) (hZ_lp : MemLp Z 2 P)
    (hW_meas : Measurable W) (hW_ind : Indep (MeasurableSpace.comap W inferInstance) (ℱ t) P)
    (hW_law : HasLaw W (noiseMeasure n d m) P) :
    P[fun ω ↦ ⟪Z ω - z_star, gradEst Γ σ δ (Z ω) (W ω)⟫_ℝ | ℱ t] =ᵐ[P]
      fun ω ↦ 2 * Γ.gap (Z ω) := by
  have hsub_lp : MemLp (fun ω ↦ Z ω - z_star) 2 P := hZ_lp.sub (memLp_const z_star)
  have hζ_lp : MemLp (fun ω ↦ gradEst Γ σ δ (Z ω) (W ω)) 2 P :=
    memLp_two_gradEst_comp Γ hSymm hσ hδ (ℱ.le t) hZ_meas hZ_lp hW_meas hW_ind hW_law
  have hint := integrable_inner_of_memLp_two hsub_lp hζ_lp
  have hf_cont : Continuous
      (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
        ⟪p.1 - z_star, gradEst Γ σ δ p.1 p.2⟫_ℝ) :=
    (continuous_fst.sub continuous_const).inner (gradEst_continuous Γ σ δ)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (f := fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      ⟪p.1 - z_star, gradEst Γ σ δ p.1 p.2⟫_ℝ)
    (ℱ.le t) hZ_meas hW_meas hW_ind hf_cont.stronglyMeasurable hint
  filter_upwards [hce] with ω hω
  rw [hω, hW_law.map_eq]
  have hcomm := (innerSL ℝ (Z ω - z_star)).integral_comp_comm
    (integrable_gradEst_noise Γ hSymm hσ hδ (Z ω))
  simp only [innerSL_apply_apply] at hcomm
  rw [hcomm, integral_gradEst Γ hSymm hσ hδ (Z ω), real_inner_comm,
    inner_gapGrad_sub_eq_two_mul_gap Γ hgap_star (Z ω)]

private lemma discrete_gronwall_prod_bound {u α β : ℕ → ℝ}
    (hα : ∀ s, 0 ≤ α s) (hβ : ∀ s, 0 ≤ β s)
    (hstep : ∀ t, u (t + 1) ≤ (1 + α t) * u t + β t) (t : ℕ) :
    u t ≤ (∏ s ∈ Finset.range t, (1 + α s)) * (u 0 + ∑ s ∈ Finset.range t, β s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let Q : ℝ := ∏ s ∈ Finset.range t, (1 + α s)
    have hQ_ge_one : 1 ≤ Q := by
      simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
        fun s _ ↦ le_add_of_nonneg_right (hα s)
    have hQ_succ_ge_one : 1 ≤ (1 + α t) * Q :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (hα t)) hQ_ge_one
    have hmul : (1 + α t) * u t ≤ (1 + α t) * (Q * (u 0 + ∑ s ∈ Finset.range t, β s)) :=
      mul_le_mul_of_nonneg_left ih (by linarith [hα t])
    have hβ_le : β t ≤ ((1 + α t) * Q) * β t :=
      le_mul_of_one_le_left (hβ t) hQ_succ_ge_one
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    linarith [hstep t,
      show (∏ s ∈ Finset.range t, (1 + α s)) * (1 + α t) *
        (u 0 + ((∑ s ∈ Finset.range t, β s) + β t)) =
        (1 + α t) * (Q * (u 0 + ∑ s ∈ Finset.range t, β s)) + ((1 + α t) * Q) * β t by
        dsimp only [Q]; ring]

/-- **Main convergence theorem** (`\label{th:main}`, `main.tex:529–531`): for any standing
quadratic game `Γ` with a GNE (`HasGNE`), `0 < μ_F`, `σ ≠ 0`, `δ ≠ 0`, and step sizes
`γ_t = g / (t + 1)` with `g > 1 / μ_F` (unconditionally, without assuming `ker(G) = ⊥`):
1. `E[F(z(t))] = O(1 / t)` as `t → ∞`;
2. `F(z(t)) → 0` almost surely;
3. `z(t) → z_∞` almost surely for a random primal-dual limit `z_∞` with `F(z_∞) = 0`;
4. `x(t) → x_∞` almost surely for a random generalized Nash equilibrium `x_∞` of `Γ`. -/
theorem main_convergence_theorem [IsProbabilityMeasure P] (Γ : QuadraticGNEGame n d m)
    (hStand : Γ.IsStandingGame) (hExist : Γ.HasGNE)
    (hmu : 0 < Γ.muF) {σ δ g : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (hg_mu : 1 / Γ.muF < g)
    (z₀ : PrimalDualSpace n d m) {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → NoiseSpace n d m}
    (hW_meas : ∀ t, Measurable (W t)) (hW_adp : ∀ t, Measurable[ℱ (t + 1)] (W t))
    (hW_ind : ∀ t, Indep (MeasurableSpace.comap (W t) inferInstance) (ℱ t) P)
    (hW_law : ∀ t, HasLaw (W t) (noiseMeasure n d m) P) :
    let γ : ℕ → ℝ := fun t ↦ g / ((t : ℝ) + 1)
    ((fun t ↦ ∫ ω, Γ.gap (algIter Γ σ δ γ z₀ W t ω) ∂P) =O[atTop]
      (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ Γ.gap (algIter Γ σ δ γ z₀ W t ω)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ z_inf : PrimalDualSpace n d m,
      Tendsto (fun t ↦ algIter Γ σ δ γ z₀ W t ω) atTop (𝓝 z_inf) ∧ Γ.gap z_inf = 0) ∧
    (∀ᵐ ω ∂P, ∃ x_inf : ActionSpace n d,
      Tendsto (fun t ↦ algActionIter Γ σ δ γ z₀ W t ω) atTop (𝓝 x_inf) ∧ Γ.IsGNE x_inf) := by
  dsimp only
  set γ : ℕ → ℝ := fun t ↦ g / ((t : ℝ) + 1)
  set LF : ℝ := 2 * ‖Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  have hg_pos : 0 < g := lt_trans (one_div_pos.mpr hmu) hg_mu
  have hc_gt_one : 1 < Γ.muF * g := by
    have := mul_lt_mul_of_pos_left hg_mu hmu
    rwa [mul_one_div_cancel hmu.ne'] at this
  have h2c_gt_one : 1 < 2 * Γ.muF * g := by linarith
  have h2c_pos : 0 < 2 * Γ.muF * g := zero_lt_one.trans h2c_gt_one
  have ⟨x_star, hx_star⟩ := hExist
  have ⟨lam_star, hgap_star⟩ := (Γ.isGNE_iff_exists_gap_eq_zero hStand x_star).mp hx_star
  let z_star : PrimalDualSpace n d m := mkPrimalDual x_star lam_star
  obtain ⟨_, _, _, C_bias, C₁, C₂, hCbias, hC₁, hC₂, _, hquad_le⟩ :=
    exists_quad_eq_and_le_integral_norm_sq_gradEst Γ hStand.1 hσ hδ
  let A₀ : ℝ := 2 * C₁
  let B₀ : ℝ := 2 * C₁ * ‖z_star‖ ^ 2 + C₂ + δ ^ 2 * C_bias
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hB₀_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hgradEst_sub_le : ∀ z : PrimalDualSpace n d m,
      ∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m) ≤ A₀ * ‖z - z_star‖ ^ 2 + B₀ := by
    intro z
    have hnorm_split : ‖z‖ ^ 2 ≤ 2 * ‖z - z_star‖ ^ 2 + 2 * ‖z_star‖ ^ 2 := by
      have htri : ‖z‖ ≤ ‖z - z_star‖ + ‖z_star‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - z_star) z_star
      nlinarith [pow_le_pow_left₀ (norm_nonneg z) htri 2,
        sq_nonneg (‖z - z_star‖ - ‖z_star‖)]
    calc
      ∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m)
          ≤ C₁ * ‖z‖ ^ 2 + C₂ + δ ^ 2 * C_bias := hquad_le z
      _ ≤ C₁ * (2 * ‖z - z_star‖ ^ 2 + 2 * ‖z_star‖ ^ 2) + C₂ + δ ^ 2 * C_bias := by gcongr
      _ = A₀ * ‖z - z_star‖ ^ 2 + B₀ := by dsimp only [A₀, B₀]; ring
  let Z : ℕ → Ω → PrimalDualSpace n d m := algIter Γ σ δ γ z₀ W
  let U : ℕ → Ω → ℝ := fun t ω ↦ ‖Z t ω - z_star‖ ^ 2
  have hadp := algIter_stronglyAdapted Γ σ δ γ z₀ hW_adp
  have hlp := algIter_memLp_two Γ hStand.1 hσ hδ γ z₀ hW_meas hW_adp hW_ind hW_law
  have hU_adp : StronglyAdapted ℱ U := fun t ↦
    (((hadp t).sub stronglyMeasurable_const).norm).pow 2
  have hU_int : ∀ t, Integrable (U t) P := fun t ↦
    ((hlp t).sub (memLp_const z_star)).norm.integrable_sq
  have hgap_int : ∀ s, Integrable (fun ω ↦ Γ.gap (Z s ω)) P := by
    intro s
    let G := Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap
    have hG : MemLp (fun ω ↦ G (Z s ω)) 2 P := memLp_two_comp_clm G (hlp s)
    exact (hG.add (memLp_const Γ.stackedOffset)).norm.integrable_sq.congr
      (ae_of_all _ fun ω ↦ (Γ.gap_eq_norm_sq_stacked _).symm)
  have hγ_sq_sum : Summable (fun t : ℕ ↦ (γ t) ^ 2) := by
    have h1 := (isRobbinsMonroStepSize_one_div_succ.summable_sq).mul_left (g ^ 2)
    refine h1.congr fun t ↦ ?_
    dsimp only [γ]; ring
  -- Step 1: One-step conditional bound on `U_t = ‖Z_t - z*‖^2`
  have hcond_U : ∀ t : ℕ, P[U (t + 1) | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 + A₀ * (γ t) ^ 2) * U t ω - 4 * γ t * Γ.gap (Z t ω) + B₀ * (γ t) ^ 2 := by
    intro t
    have hγ_pos : 0 < γ t := div_pos hg_pos (by positivity)
    set ζ := fun ω ↦ gradEst Γ σ δ (Z t ω) (W t ω)
    have hζ_lp : MemLp ζ 2 P :=
      memLp_two_gradEst_comp Γ hStand.1 hσ hδ (ℱ.le t) (hadp t).measurable (hlp t)
        (hW_meas t) (hW_ind t) (hW_law t)
    have hinner_int := integrable_inner_of_memLp_two ((hlp t).sub (memLp_const z_star)) hζ_lp
    have hnorm_sq_int : Integrable (fun ω ↦ ‖ζ ω‖ ^ 2) P := hζ_lp.norm.integrable_sq
    have hpt : ∀ ω, U (t + 1) ω =
        U t ω - (2 * γ t) * ⟪Z t ω - z_star, ζ ω⟫_ℝ + (γ t) ^ 2 * ‖ζ ω‖ ^ 2 := by
      intro ω
      dsimp only [U, Z]
      rw [algIter_succ, sub_right_comm, norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_pos.le, mul_pow]
      ring
    have hce_eq : P[U (t + 1) | ℱ t] =ᵐ[P]
        fun ω ↦ P[U t | ℱ t] ω -
          (2 * γ t) * P[fun ω' ↦ ⟪Z t ω' - z_star, ζ ω'⟫_ℝ | ℱ t] ω +
          (γ t) ^ 2 * P[fun ω' ↦ ‖ζ ω'‖ ^ 2 | ℱ t] ω := by
      have hfun : U (t + 1) = fun ω ↦
          (U t ω - (2 * γ t) * ⟪Z t ω - z_star, ζ ω⟫_ℝ) + (γ t) ^ 2 * ‖ζ ω‖ ^ 2 :=
        funext hpt
      have h1 := condExp_add ((hU_int t).sub (hinner_int.const_mul (2 * γ t)))
        (hnorm_sq_int.const_mul ((γ t) ^ 2)) (ℱ t)
      have h2 := condExp_sub (hU_int t) (hinner_int.const_mul (2 * γ t)) (ℱ t)
      have h3 := condExp_smul (μ := P) (2 * γ t) (fun ω' ↦ ⟪Z t ω' - z_star, ζ ω'⟫_ℝ) (ℱ t)
      have h4 := condExp_smul (μ := P) ((γ t) ^ 2) (fun ω' ↦ ‖ζ ω'‖ ^ 2) (ℱ t)
      rw [hfun]
      filter_upwards [h1, h2, h3, h4] with ω h1ω h2ω h3ω h4ω
      simp only [Pi.add_apply, Pi.sub_apply] at h1ω h2ω
      change P[fun ω' ↦ (2 * γ t) * ⟪Z t ω' - z_star, ζ ω'⟫_ℝ | ℱ t] ω =
        (2 * γ t) * P[fun ω' ↦ ⟪Z t ω' - z_star, ζ ω'⟫_ℝ | ℱ t] ω at h3ω
      change P[fun ω' ↦ (γ t) ^ 2 * ‖ζ ω'‖ ^ 2 | ℱ t] ω =
        (γ t) ^ 2 * P[fun ω' ↦ ‖ζ ω'‖ ^ 2 | ℱ t] ω at h4ω
      exact h1ω.trans (by rw [h2ω, h3ω, h4ω])
    have hce_U : P[U t | ℱ t] = U t :=
      condExp_of_stronglyMeasurable (ℱ.le t) (hU_adp t) (hU_int t)
    have hce_in := condExp_inner_sub_gradEst_ae_eq Γ hStand.1 hgap_star hσ hδ t
      (hadp t).measurable (hlp t) (hW_meas t) (hW_ind t) (hW_law t)
    have hce_n2 := condExp_norm_sq_gradEst_ae_eq Γ hStand.1 hσ hδ (ℱ.le t)
      (hadp t).measurable (hlp t) (hW_meas t) (hW_ind t) (hW_law t)
    filter_upwards [hce_eq, hce_in, hce_n2] with ω heq hin hn2
    rw [heq, hce_U, hin, hn2]
    have hquad_ω := mul_le_mul_of_nonneg_left (hgradEst_sub_le (Z t ω)) (sq_nonneg (γ t))
    dsimp only [U] at hquad_ω ⊢
    linarith
  -- Step 2: Robbins–Siegmund on `U_t` yields a.s. boundedness `hbdd` and iterate/gap convergence
  let β_RS : ℕ → Ω → ℝ := fun t _ ↦ A₀ * (γ t) ^ 2
  let D_RS : ℕ → Ω → ℝ := fun t ω ↦ 4 * γ t * Γ.gap (Z t ω)
  let ξ_RS : ℕ → Ω → ℝ := fun t _ ↦ B₀ * (γ t) ^ 2
  have hasm : IsAlmostSupermartingale U β_RS D_RS ξ_RS ℱ P := by
    refine isAlmostSupermartingale_iff.mpr ⟨hU_adp, fun _ ↦ stronglyMeasurable_const,
      fun t ↦ ((gap_continuous Γ).stronglyMeasurable.comp_measurable
        (hadp t).measurable).const_mul (4 * γ t),
      fun _ ↦ stronglyMeasurable_const, hU_int,
      fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
      fun t ↦ ae_of_all _ fun _ ↦ mul_nonneg hA₀_nn (sq_nonneg (γ t)),
      fun t ↦ ae_of_all _ fun ω ↦ by
        have : 0 < γ t := div_pos hg_pos (by positivity)
        exact mul_nonneg (by positivity) (Γ.gap_nonneg _),
      fun t ↦ ae_of_all _ fun _ ↦ mul_nonneg hB₀_nn (sq_nonneg (γ t)),
      hcond_U⟩
  obtain ⟨_, hU_tendsto⟩ := hasm.ae_summable_and_exists_tendsto
    (ae_of_all _ fun _ ↦ hγ_sq_sum.mul_left A₀)
    (ae_of_all _ fun _ ↦ hγ_sq_sum.mul_left B₀)
  have hbdd : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ t : ℕ, ‖Z t ω‖ ≤ B := by
    filter_upwards [hU_tendsto] with ω ⟨_, _, hu_lim⟩
    obtain ⟨M_u, hM_u⟩ := hu_lim.bddAbove_range
    let R := max M_u 0
    refine ⟨Real.sqrt R + ‖z_star‖, fun t ↦ ?_⟩
    have hUt : ‖Z t ω - z_star‖ ^ 2 ≤ R :=
      (hM_u (Set.mem_range_self t)).trans (le_max_left M_u 0)
    have hsub : ‖Z t ω - z_star‖ ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hUt
    calc
      ‖Z t ω‖ = ‖(Z t ω - z_star) + z_star‖ := by abel_nf
      _ ≤ ‖Z t ω - z_star‖ + ‖z_star‖ := norm_add_le _ _
      _ ≤ Real.sqrt R + ‖z_star‖ := add_le_add hsub le_rfl
  obtain ⟨hz_ae, hx_ae⟩ := tendsto_algIter_ae_of_ae_bdd Γ hStand hExist hmu hσ hδ hg_pos z₀
    hW_meas hW_adp hW_ind hW_law hbdd
  have hgap_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Γ.gap (Z t ω)) atTop (𝓝 0) := by
    filter_upwards [hz_ae] with ω ⟨z_inf, hzω, hgap0⟩
    have hcont := ((gap_continuous Γ).tendsto z_inf).comp hzω
    rwa [hgap0] at hcont
  -- Step 3: Discrete Gronwall on `E[U_t]` bounds `sup_t E[‖ζ_t‖^2] ≤ K_ζ`, then Smoothness + PL
  -- + `chung_isBigO_shift_one` gives `E[F(Z_t)] = O(1 / t)`
  let u_exp : ℕ → ℝ := fun t ↦ ∫ ω, U t ω ∂P
  have hu_exp_nn : ∀ t, 0 ≤ u_exp t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hu_step : ∀ t, u_exp (t + 1) ≤
      (1 + A₀ * (γ t) ^ 2) * u_exp t + B₀ * (γ t) ^ 2 := by
    intro t
    have hγ_pos : 0 < γ t := div_pos hg_pos (by positivity)
    have hcond_le : P[U (t + 1) | ℱ t] ≤ᵐ[P]
        fun ω ↦ (1 + A₀ * (γ t) ^ 2) * U t ω + B₀ * (γ t) ^ 2 := by
      filter_upwards [hcond_U t] with ω hω
      have hgap_nn : 0 ≤ 4 * γ t * Γ.gap (Z t ω) :=
        mul_nonneg (by positivity) (Γ.gap_nonneg _)
      linarith
    have hrhs_int : Integrable
        (fun ω ↦ (1 + A₀ * (γ t) ^ 2) * U t ω + B₀ * (γ t) ^ 2) P :=
      ((hU_int t).const_mul _).add (integrable_const _)
    calc
      u_exp (t + 1) = ∫ ω, P[U (t + 1) | ℱ t] ω ∂P := (integral_condExp (ℱ.le t)).symm
      _ ≤ ∫ ω, ((1 + A₀ * (γ t) ^ 2) * U t ω + B₀ * (γ t) ^ 2) ∂P :=
          integral_mono_ae integrable_condExp hrhs_int hcond_le
      _ = (1 + A₀ * (γ t) ^ 2) * u_exp t + B₀ * (γ t) ^ 2 := by
          rw [integral_add (f := fun ω ↦ (1 + A₀ * (γ t) ^ 2) * U t ω)
              (g := fun _ ↦ B₀ * (γ t) ^ 2) ((hU_int t).const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
  let S_γ : ℝ := ∑' s : ℕ, (γ s) ^ 2
  have hS_γ_nn : 0 ≤ S_γ := tsum_nonneg fun _ ↦ sq_nonneg _
  let M_U : ℝ := Real.exp (A₀ * S_γ) * (u_exp 0 + B₀ * S_γ)
  have hu_bdd : ∀ t, u_exp t ≤ M_U := by
    intro t
    have hgron := discrete_gronwall_prod_bound
      (α := fun s ↦ A₀ * (γ s) ^ 2) (β := fun s ↦ B₀ * (γ s) ^ 2)
      (fun s ↦ mul_nonneg hA₀_nn (sq_nonneg (γ s)))
      (fun s ↦ mul_nonneg hB₀_nn (sq_nonneg (γ s)))
      hu_step t
    have hprod_le : (∏ s ∈ Finset.range t, (1 + A₀ * (γ s) ^ 2)) ≤ Real.exp (A₀ * S_γ) := by
      calc
        ∏ s ∈ Finset.range t, (1 + A₀ * (γ s) ^ 2)
            ≤ ∏ s ∈ Finset.range t, Real.exp (A₀ * (γ s) ^ 2) :=
          Finset.prod_le_prod₀
            (fun s _ ↦ add_nonneg zero_le_one (mul_nonneg hA₀_nn (sq_nonneg (γ s))))
            fun s _ ↦ by linarith [Real.add_one_le_exp (A₀ * (γ s) ^ 2)]
        _ = Real.exp (∑ s ∈ Finset.range t, A₀ * (γ s) ^ 2) := (Real.exp_sum _ _).symm
        _ = Real.exp (A₀ * ∑ s ∈ Finset.range t, (γ s) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ Real.exp (A₀ * S_γ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (hγ_sq_sum.sum_le_tsum (Finset.range t) fun s _ ↦ sq_nonneg (γ s)) hA₀_nn)
    have hsum_le : u_exp 0 + ∑ s ∈ Finset.range t, B₀ * (γ s) ^ 2 ≤ u_exp 0 + B₀ * S_γ := by
      rw [← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hγ_sq_sum.sum_le_tsum (Finset.range t) fun s _ ↦ sq_nonneg (γ s)) hB₀_nn)
    have hsum_nn : 0 ≤ u_exp 0 + ∑ s ∈ Finset.range t, B₀ * (γ s) ^ 2 :=
      add_nonneg (hu_exp_nn 0)
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg hB₀_nn (sq_nonneg (γ s)))
    exact hgron.trans (mul_le_mul hprod_le hsum_le hsum_nn (Real.exp_nonneg _))
  let K_ζ : ℝ := A₀ * M_U + B₀
  have hK_ζ_nn : 0 ≤ K_ζ := by
    have : 0 ≤ M_U := mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (hu_exp_nn 0) (mul_nonneg hB₀_nn hS_γ_nn))
    dsimp only [K_ζ]; positivity
  have hgap_exp_step : ∀ t : ℕ,
      ∫ ω, Γ.gap (Z (t + 1) ω) ∂P ≤
        (1 - (2 * Γ.muF * g) / ((t : ℝ) + 1)) * (∫ ω, Γ.gap (Z t ω) ∂P) +
          (LF * K_ζ * g ^ 2 / 2) / ((t : ℝ) + 1) ^ 2 := by
    intro t
    have hγ_pos : 0 < γ t := div_pos hg_pos (by positivity)
    set ζ := fun ω ↦ gradEst Γ σ δ (Z t ω) (W t ω)
    have hζ_lp : MemLp ζ 2 P :=
      memLp_two_gradEst_comp Γ hStand.1 hσ hδ (ℱ.le t) (hadp t).measurable (hlp t)
        (hW_meas t) (hW_ind t) (hW_law t)
    have hgrad_lp : MemLp (fun ω ↦ Γ.gapGrad (Z t ω)) 2 P := by
      let HCL := Γ.gapHessian.toEuclideanLin.toContinuousLinearMap
      let b₀ : PrimalDualSpace n d m :=
        (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin Γ.stackedOffset
      have hfun : (fun ω ↦ Γ.gapGrad (Z t ω)) = fun ω ↦ HCL (Z t ω) + b₀ :=
        funext fun ω ↦ Γ.gapGrad_eq_gapHessian_add (Z t ω)
      rw [hfun]
      exact (memLp_two_comp_clm HCL (hlp t)).add (memLp_const b₀)
    have hinner_int := integrable_inner_of_memLp_two hgrad_lp hζ_lp
    have hnorm_sq_int : Integrable (fun ω ↦ ‖ζ ω‖ ^ 2) P := hζ_lp.norm.integrable_sq
    have hpoint : ∀ ω, Γ.gap (Z (t + 1) ω) ≤
        Γ.gap (Z t ω) - γ t * ⟪Γ.gapGrad (Z t ω), ζ ω⟫_ℝ +
          (LF / 2) * (γ t) ^ 2 * ‖ζ ω‖ ^ 2 := by
      intro ω
      have hsm := (Γ.gap_lipschitz_smooth (Z t ω) (-(γ t • ζ ω))).1
      change Γ.gap (Z t ω + -(γ t • ζ ω)) ≤
        Γ.gap (Z t ω) + ⟪Γ.gapGrad (Z t ω), -(γ t • ζ ω)⟫_ℝ +
          (LF / 2) * ‖-(γ t • ζ ω)‖ ^ 2 at hsm
      rw [← sub_eq_add_neg, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hγ_pos.le, mul_pow] at hsm
      have hsucc : Z (t + 1) ω = Z t ω - γ t • ζ ω := rfl
      rw [hsucc]
      linarith [show (LF / 2) * ((γ t) ^ 2 * ‖ζ ω‖ ^ 2) =
        (LF / 2) * (γ t) ^ 2 * ‖ζ ω‖ ^ 2 by ring]
    have hint_pt : ∫ ω, Γ.gap (Z (t + 1) ω) ∂P ≤
        ∫ ω, ((Γ.gap (Z t ω) - γ t * ⟪Γ.gapGrad (Z t ω), ζ ω⟫_ℝ) +
          ((LF / 2) * (γ t) ^ 2) * ‖ζ ω‖ ^ 2) ∂P := by
      refine integral_mono (hgap_int (t + 1))
        (((hgap_int t).sub (hinner_int.const_mul (γ t))).add
          (hnorm_sq_int.const_mul ((LF / 2) * (γ t) ^ 2)))
        fun ω ↦ ?_
      dsimp only
      linarith [hpoint ω]
    rw [integral_add
        (f := fun ω ↦ Γ.gap (Z t ω) - γ t * ⟪Γ.gapGrad (Z t ω), ζ ω⟫_ℝ)
        (g := fun ω ↦ ((LF / 2) * (γ t) ^ 2) * ‖ζ ω‖ ^ 2)
        ((hgap_int t).sub (hinner_int.const_mul (γ t)))
        (hnorm_sq_int.const_mul ((LF / 2) * (γ t) ^ 2)),
      integral_sub
        (f := fun ω ↦ Γ.gap (Z t ω))
        (g := fun ω ↦ γ t * ⟪Γ.gapGrad (Z t ω), ζ ω⟫_ℝ)
        (hgap_int t) (hinner_int.const_mul (γ t)),
      integral_const_mul, integral_const_mul] at hint_pt
    have hin_eq : ∫ ω, ⟪Γ.gapGrad (Z t ω), ζ ω⟫_ℝ ∂P = ∫ ω, ‖Γ.gapGrad (Z t ω)‖ ^ 2 ∂P := by
      calc
        ∫ ω, ⟪Γ.gapGrad (Z t ω), ζ ω⟫_ℝ ∂P
            = ∫ ω, P[fun ω' ↦ ⟪Γ.gapGrad (Z t ω'), ζ ω'⟫_ℝ | ℱ t] ω ∂P :=
          (integral_condExp (ℱ.le t)).symm
        _ = ∫ ω, ‖Γ.gapGrad (Z t ω)‖ ^ 2 ∂P :=
          integral_congr_ae (condExp_inner_gapGrad_gradEst_ae_eq Γ hStand.1 hσ hδ (ℱ.le t)
            (hadp t).measurable (hlp t) (hW_meas t) (hW_ind t) (hW_law t))
    have hPL_int : 2 * Γ.muF * (∫ ω, Γ.gap (Z t ω) ∂P) ≤ ∫ ω, ‖Γ.gapGrad (Z t ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono ((hgap_int t).const_mul _) hgrad_lp.norm.integrable_sq fun ω ↦
        Γ.gap_polyakLojasiewicz hStand hExist (Z t ω)
    have hζ_le : ∫ ω, ‖ζ ω‖ ^ 2 ∂P ≤ K_ζ := by
      have hce_n2 := condExp_norm_sq_gradEst_ae_eq Γ hStand.1 hσ hδ (ℱ.le t)
        (hadp t).measurable (hlp t) (hW_meas t) (hW_ind t) (hW_law t)
      have hdom_int : Integrable (fun ω ↦ A₀ * U t ω + B₀) P :=
        ((hU_int t).const_mul A₀).add (integrable_const B₀)
      calc
        ∫ ω, ‖ζ ω‖ ^ 2 ∂P = ∫ ω, P[fun ω' ↦ ‖ζ ω'‖ ^ 2 | ℱ t] ω ∂P :=
            (integral_condExp (ℱ.le t)).symm
        _ ≤ ∫ ω, (A₀ * U t ω + B₀) ∂P := by
            refine integral_mono_ae integrable_condExp hdom_int ?_
            filter_upwards [hce_n2] with ω hω
            rw [hω]
            exact hgradEst_sub_le (Z t ω)
        _ = A₀ * u_exp t + B₀ := by
            rw [integral_add (f := fun ω ↦ A₀ * U t ω) (g := fun _ ↦ B₀)
                ((hU_int t).const_mul A₀) (integrable_const B₀),
              integral_const_mul, integral_const, probReal_univ, one_smul]
        _ ≤ A₀ * M_U + B₀ := add_le_add (mul_le_mul_of_nonneg_left (hu_bdd t) hA₀_nn) le_rfl
    have hLF_nn : 0 ≤ (LF / 2) * (γ t) ^ 2 := by dsimp only [LF]; positivity
    have h1 : γ t * (2 * Γ.muF * ∫ ω, Γ.gap (Z t ω) ∂P) ≤
        γ t * ∫ ω, ⟪Γ.gapGrad (Z t ω), ζ ω⟫_ℝ ∂P := by
      rw [hin_eq]
      exact mul_le_mul_of_nonneg_left hPL_int hγ_pos.le
    have h2 : ((LF / 2) * (γ t) ^ 2) * ∫ ω, ‖ζ ω‖ ^ 2 ∂P ≤
        (LF * K_ζ * g ^ 2 / 2) / ((t : ℝ) + 1) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hζ_le hLF_nn
      have hrew : ((LF / 2) * (γ t) ^ 2) * K_ζ =
          (LF * K_ζ * g ^ 2 / 2) / ((t : ℝ) + 1) ^ 2 := by
        dsimp only [γ]; field_simp
      linarith
    have h3 : (1 - (2 * Γ.muF * g) / ((t : ℝ) + 1)) * (∫ ω, Γ.gap (Z t ω) ∂P) =
        (∫ ω, Γ.gap (Z t ω) ∂P) - γ t * (2 * Γ.muF * ∫ ω, Γ.gap (Z t ω) ∂P) := by
      dsimp only [γ]; ring
    linarith
  let d_const : ℝ := (LF * K_ζ * g ^ 2 / 2) + 1
  have hd_pos : 0 < d_const := by
    dsimp only [d_const, LF]
    positivity
  have hbigO : (fun t ↦ ∫ ω, Γ.gap (Z t ω) ∂P) =O[atTop]
      (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) := by
    have hchung := chung_isBigO_shift_one
      (u := fun t ↦ ∫ ω, Γ.gap (Z t ω) ∂P)
      (fun t ↦ integral_nonneg fun ω ↦ Γ.gap_nonneg _)
      h2c_pos hd_pos zero_lt_one h2c_gt_one (n₀ := 0) (fun t _ ↦ by
        have hstep := hgap_exp_step t
        have hnum_le : LF * K_ζ * g ^ 2 / 2 ≤ d_const := by dsimp only [d_const]; linarith
        have hdiv_le : (LF * K_ζ * g ^ 2 / 2) / ((t : ℝ) + 1) ^ 2 ≤
            d_const / ((t : ℝ) + 1) ^ (1 + 1 : ℝ) := by
          norm_num
          exact div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
        linarith)
    simpa only [Real.rpow_one] using hchung.2
  exact ⟨hbigO, hgap_ae, hz_ae, hx_ae⟩

end MainConvergence

end Papers.arxiv_2512_18330
