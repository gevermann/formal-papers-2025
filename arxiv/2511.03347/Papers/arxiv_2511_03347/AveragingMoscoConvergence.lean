module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.VaryingMosco
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_03347.EffectiveDirichletForm
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import PaperLib.Analysis.Variational.VaryingFormSemigroup
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic

/-!
# Slow-Fast Mosco, Resolvent, and Semigroup Convergence

This module completes the formalization of Section 4.3 of Ayala,
Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms:

1. **Kuwae–Shioya Hilbert convergence and Kolesnikov datum**:
   convergence of ambient $L^2$ spaces (`liftHilbertConvergence`, `convHilSpaceWarmup_L2`),
   isometric convergence of the form Hilbert spaces $H_{n+1}^1(\mu) \to H^1(\mu_\infty)$
   (`convHilSpaceWarmup_formSpace`, `liftFormEmbedding_norm`), and the Kolesnikov core-convergence
   datum (`slowFastKolesnikovConvergence`).
2. **Mosco, strong resolvent, and strong semigroup convergence**: Mosco
   convergence of $(E_{n+1}, D(E_{n+1}))$ to $(E, D(E))$ (`slowFast_tendstoMoscoForm`), strong
   resolvent convergence (`slowFast_tendstoResolventStrong`), and strong semigroup convergence
   (`slowFast_tendstoSemigroupStrong`).
3. **Fast Poincaré inequality, quadratic Gaussian witness, and §4.3 Case-1 disproofs**: the
   uniform conditional-slice Poincaré predicate (`HasUniformFastPoincare`), exact identification
   $\mu^x = \mathcal{N}(0, 1)$ for the quadratic confining potential
   (`conditionalSliceMeasure_quadratic_eq_gaussianReal`,
   `poincareInequality_conditionalSliceMeasure_quadratic`), the full joint witness
   (`slowFast_quadratic_mosco_semigroup_witness`), and Case-1 disproofs of the $\sqrt{n}$
   diffusion matrix typo and the negative $-\partial_x \ln Z_V$ generator sign.

## Main declarations

* `Papers.arxiv_2511_03347.liftHilbertConvergence`,
  `Papers.arxiv_2511_03347.convHilSpaceWarmup_L2`,
  `Papers.arxiv_2511_03347.convHilSpaceWarmup_formSpace`,
  `Papers.arxiv_2511_03347.liftFormEmbedding_norm`,
  `Papers.arxiv_2511_03347.slowFastKolesnikovConvergence`.
* `Papers.arxiv_2511_03347.slowFast_tendstoMoscoForm`,
  `Papers.arxiv_2511_03347.slowFast_tendstoResolventStrong`,
  `Papers.arxiv_2511_03347.slowFast_tendstoSemigroupStrong`,
  `Papers.arxiv_2511_03347.effectiveDirichletForm_bilinear_contDiff_eq_neg_integral_generator`.
* `Papers.arxiv_2511_03347.HasUniformFastPoincare`,
  `Papers.arxiv_2511_03347.conditionalSliceMeasure_quadratic_eq_gaussianReal`,
  `Papers.arxiv_2511_03347.poincareInequality_conditionalSliceMeasure_quadratic`,
  `Papers.arxiv_2511_03347.slowFast_quadratic_mosco_semigroup_witness`.
* `Papers.arxiv_2511_03347.not_diffusionMatrix_slowFast2DVol_sqrt_n`,
  `Papers.arxiv_2511_03347.paperEffectiveGenerator`,
  `Papers.arxiv_2511_03347.not_paperEffectiveGenerator_eq_effective`.

## Source correspondence

Corresponds to `main.tex` lines `743-884` (§4.1–§4.3) and Appendix B
lines `1069-1162`.

## Formalization Notes

Two Case-1 discrepancies in `arXiv:2511.03347v1` (§4.3) are verified and disproved:
1. `main.tex:802`: the $(2, 2)$-entry of $M_n = \sigma_n \sigma_n^\top$ is $n\,\sigma_2^2$
   (`diffusionMatrix_slowFast2DVol`), not $\sqrt{n}\,\sigma_2^2$
   (`not_diffusionMatrix_slowFast2DVol_sqrt_n`).
2. `main.tex:820`: the effective 1D limiting generator has $+\bar{\sigma}_1^2 \partial_x \ln Z_V$
   (`effectiveItoGenerator_eq_langevin1D_klimontovich`), not
   $-\bar{\sigma}_1^2 \partial_x \ln Z_V$ (`paperEffectiveGenerator`, disproved at $x = 1$ in
   `not_paperEffectiveGenerator_eq_effective`).
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Set ProbabilityTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Section 4.3.5: Hilbert Space Convergence and Kolesnikov Datum -/

/-- Kuwae–Shioya convergence datum of the ambient $L^2$ Hilbert spaces
$L^2(\mathbb{R}^2, \mu) \to L^2(\mathbb{R}, \mu_\infty)$ along `liftEmbedding`. -/
noncomputable def liftHilbertConvergence (V : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) :
    Variational.HilbertConvergence (Lp ℝ 2 (marginalGibbsMeasure V Z_V))
      (fun _ : ℕ ↦ Lp ℝ 2 (gibbs2DMeasure V Z_V)) :=
  Variational.HilbertConvergence.ofLinearIsometry (fun _ : ℕ ↦ liftEmbedding V Z_V hV)

/-- Definitional equality for `liftHilbertConvergence`. -/
theorem liftHilbertConvergence_def (V : ℝ → ℝ → ℝ) (Z_V : ℝ) (hV : IsSlowFastConfining V) :
    liftHilbertConvergence V Z_V hV =
      Variational.HilbertConvergence.ofLinearIsometry (fun _ : ℕ ↦ liftEmbedding V Z_V hV) := by
  rfl

/-- Core of `liftHilbertConvergence` is the full space `⊤`. -/
theorem liftHilbertConvergence_core (V : ℝ → ℝ → ℝ) (Z_V : ℝ) (hV : IsSlowFastConfining V) :
    (liftHilbertConvergence V Z_V hV).core = ⊤ := by rfl

/-- Embedding action of `liftHilbertConvergence` coincides with `liftEmbedding`. -/
@[simp] theorem liftHilbertConvergence_embed_apply (V : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) (n : ℕ) (u : (liftHilbertConvergence V Z_V hV).core) :
    (liftHilbertConvergence V Z_V hV).embed n u =
      liftEmbedding V Z_V hV (u : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) := by rfl

/-- Kuwae–Shioya Hilbert space convergence at the ambient $L^2$ level along `liftEmbedding`. -/
noncomputable def convHilSpaceWarmup_L2 (V : ℝ → ℝ → ℝ) (Z_V : ℝ)
    (hV : IsSlowFastConfining V) :
    Variational.HilbertConvergence (Lp ℝ 2 (marginalGibbsMeasure V Z_V))
      (fun _ : ℕ ↦ Lp ℝ 2 (gibbs2DMeasure V Z_V)) :=
  liftHilbertConvergence V Z_V hV

/-- Definitional equality between `convHilSpaceWarmup_L2` and `liftHilbertConvergence`. -/
theorem convHilSpaceWarmup_L2_def (V : ℝ → ℝ → ℝ) (Z_V : ℝ) (hV : IsSlowFastConfining V) :
    convHilSpaceWarmup_L2 V Z_V hV = liftHilbertConvergence V Z_V hV := by rfl

/-- Kuwae–Shioya convergence of the weighted Sobolev form Hilbert spaces
$H_{n+1}^1(\mu) \to H^1(\mu_\infty)$ along `liftFormEmbedding`. -/
noncomputable def convHilSpaceWarmup_formSpace {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁)) :
    Variational.HilbertConvergence
      (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).FormSpace
      (fun n : ℕ ↦
        (slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
          ((isSlowFastConfining_iff V).mp hV).1.continuous
          hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).FormSpace) :=
  Variational.HilbertConvergence.ofLinearIsometry fun n ↦
    liftFormEmbedding (Nat.succ_pos n) hV hZ hσ₁_cont hσ₁_pos hσ₁_int
      hσ₂_cont hσ₂_pos hZ_cont hσeff_cont

/-- Definitional equality for `convHilSpaceWarmup_formSpace`. -/
theorem convHilSpaceWarmup_formSpace_def {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁)) :
    convHilSpaceWarmup_formSpace hV hZ hσ₁_cont hσ₁_pos hσ₁_int
        hσ₂_cont hσ₂_pos hZ_cont hσeff_cont =
      Variational.HilbertConvergence.ofLinearIsometry fun n ↦
        liftFormEmbedding (Nat.succ_pos n) hV hZ hσ₁_cont hσ₁_pos hσ₁_int
          hσ₂_cont hσ₂_pos hZ_cont hσeff_cont := by
  rfl

/-- Embedding action of `convHilSpaceWarmup_formSpace` coincides with `liftFormEmbedding`. -/
@[simp] theorem convHilSpaceWarmup_formSpace_embed_apply {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁)) (n : ℕ)
    (f : (convHilSpaceWarmup_formSpace hV hZ hσ₁_cont hσ₁_pos hσ₁_int
      hσ₂_cont hσ₂_pos hZ_cont hσeff_cont).core) :
    (convHilSpaceWarmup_formSpace hV hZ hσ₁_cont hσ₁_pos hσ₁_int
        hσ₂_cont hσ₂_pos hZ_cont hσeff_cont).embed n f =
      liftFormEmbedding (Nat.succ_pos n) hV hZ hσ₁_cont hσ₁_pos hσ₁_int
        hσ₂_cont hσ₂_pos hZ_cont hσeff_cont (f : _) := by rfl

/-- The form-space lift $\Phi_{n+1}^1$ is an exact $H^1$ isometry:
$\|\Phi_{n+1}^1 f\|_{H_{n+1}^1(\mu)} = \|f\|_{H^1(\mu_\infty)}$. -/
theorem liftFormEmbedding_norm {n : ℕ} {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (f : (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
      (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).FormSpace) :
    ‖liftFormEmbedding (Nat.succ_pos n) hV hZ hσ₁_cont hσ₁_pos hσ₁_int
      hσ₂_cont hσ₂_pos hZ_cont hσeff_cont f‖ = ‖f‖ :=
  LinearIsometry.norm_map _ f

/-- Kolesnikov convergence datum connecting `slowFastDirichletForm (n + 1)` on
$L^2(\mathbb{R}^2, \mu)$ to `effectiveDirichletForm` on $L^2(\mathbb{R}, \mu_\infty)$ along
`liftHilbertConvergence` with full form core `⊤`. -/
noncomputable def slowFastKolesnikovConvergence {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁)) :
    Variational.KolesnikovConvergence (liftHilbertConvergence V Z_V hV)
      (fun n : ℕ ↦ slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos)
      (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)) where
  formCore := ⊤
  dense_formCore := by simp [dense_univ]
  core_mem _ := trivial
  embed_mem_domain n v := by
    rw [liftHilbertConvergence_embed_apply]
    exact (liftEmbedding_mem_slowFast_iff (n := n + 1) (hn := Nat.succ_pos n) hV hZ
      hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont
      ((v.1 : _) : Lp ℝ 2 (marginalGibbsMeasure V Z_V))).mpr v.1.val.2
  tendsto_eval v := by
    have heq :
        (fun n : ℕ ↦
          (slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
            ((isSlowFastConfining_iff V).mp hV).1.continuous
            hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).eval
            ((liftHilbertConvergence V Z_V hV).embed n
              ⟨((v.1 : _) : Lp ℝ 2 (marginalGibbsMeasure V Z_V)), trivial⟩)) =
          fun _ : ℕ ↦
            (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
              (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).eval
              ((v.1 : _) : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) :=
      funext fun n ↦ by
        rw [liftHilbertConvergence_embed_apply]
        exact projDirformagrees_eval hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
          hZ_cont hσeff_cont ((v.1 : _) : Lp ℝ 2 (marginalGibbsMeasure V Z_V))
    rw [heq]
    exact tendsto_const_nhds

/-- Form core of `slowFastKolesnikovConvergence` is the full space `⊤`. -/
theorem slowFastKolesnikovConvergence_formCore {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁)) :
    (slowFastKolesnikovConvergence hV hZ hσ₁_cont hσ₁_pos hσ₁_int
      hσ₂_cont hσ₂_pos hZ_cont hσeff_cont).formCore = ⊤ := by rfl

/-! ### Section 4.3.6: Mosco, Strong Resolvent, and Strong Semigroup Convergence -/

private lemma measure_restrict_ball_le_gibbs2D {V : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V) (p₀ : ℝ × ℝ) :
    ∃ cV : ℝ, 0 < cV ∧
      volume.restrict (Metric.ball p₀ 1) ≤ (ENNReal.ofReal cV)⁻¹ • gibbs2DMeasure V Z_V := by
  obtain ⟨pV, _, hpV⟩ := (isCompact_closedBall p₀ 1).exists_isMinOn
    ⟨p₀, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)).continuousOn
  let cV : ℝ := Z_V⁻¹ * Real.exp (-V pV.1 pV.2)
  have hcV : 0 < cV := mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  refine ⟨cV, hcV, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  let B : Set (ℝ × ℝ) := Metric.ball p₀ 1
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, gibbs2DMeasure_def,
    withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcV).ne'),
    ← lintegral_indicator_one (hs.inter hBm), ← lintegral_indicator hs]
  refine lintegral_mono_ae ?_
  have hw : ∀ p ∈ B, ENNReal.ofReal cV ≤ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)) :=
    fun p hp ↦ ENNReal.ofReal_le_ofReal (hpV (Metric.ball_subset_closedBall hp))
  refine Filter.Eventually.of_forall fun p ↦ ?_
  by_cases hps : p ∈ s
  · by_cases hpB : p ∈ B
    · simp only [Set.indicator_of_mem (Set.mem_inter hps hpB),
        Set.indicator_of_mem hps, Pi.one_apply]
      rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcV).ne' ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hw p hpB) _
    · simp [hps, hpB]
  · simp [hps]

private lemma locallyIntegrable_mul_inv_of_memLp_gibbs2D {V : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    {w : ℝ × ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ p, 0 < w p)
    (f : Lp ℝ 2 (gibbs2DMeasure V Z_V)) :
    LocallyIntegrable (fun p : ℝ × ℝ ↦ (f : ℝ × ℝ → ℝ) p * (w p)⁻¹) volume := by
  intro p₀
  let B : Set (ℝ × ℝ) := Metric.ball p₀ 1
  obtain ⟨cV, hcV, hle⟩ := measure_restrict_ball_le_gibbs2D hV_cont hZ p₀
  have hc_ne_top : (ENNReal.ofReal cV)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcV).ne'
  have hf2 : MemLp (f : ℝ × ℝ → ℝ) 2 (volume.restrict B) :=
    ((Lp.memLp f).smul_measure hc_ne_top).mono_measure hle
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [B] using measure_ball_lt_top⟩
  have hf1 : Integrable (f : ℝ × ℝ → ℝ) (volume.restrict B) :=
    memLp_one_iff_integrable.mp (hf2.mono_exponent one_le_two)
  obtain ⟨pw, _, hpw⟩ := (isCompact_closedBall p₀ 1).exists_isMaxOn
    ⟨p₀, Metric.mem_closedBall_self zero_le_one⟩
    (hw_cont.inv₀ fun p ↦ (hw_pos p).ne').continuousOn
  have hbd : ∀ᵐ p ∂(volume.restrict B), ‖(w p)⁻¹‖ ≤ (w pw)⁻¹ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw_pos p))]
    exact hpw (Metric.ball_subset_closedBall hp)
  have hmul : Integrable (fun p : ℝ × ℝ ↦ (w p)⁻¹ * (f : ℝ × ℝ → ℝ) p) (volume.restrict B) :=
    hf1.bdd_mul (hw_cont.inv₀ fun p ↦ (hw_pos p).ne').aestronglyMeasurable hbd
  refine ⟨B, Metric.ball_mem_nhds p₀ zero_lt_one, ?_⟩
  rw [IntegrableOn]
  simpa [mul_comm] using hmul

private lemma weakLineDeriv_of_weak_L2_limit {V : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    {w : ℝ × ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ p, 0 < w p) (v : ℝ × ℝ)
    {u_seq : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V)} {g : Lp ℝ 2 (gibbs2DMeasure V Z_V)}
    (hu_lim : ∀ q : Lp ℝ 2 (gibbs2DMeasure V Z_V),
      Tendsto (fun m ↦ ⟪u_seq m, q⟫_ℝ) atTop (𝓝 ⟪g, q⟫_ℝ))
    {W_seq : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V)} {Wlim : Lp ℝ 2 (gibbs2DMeasure V Z_V)}
    (hW_lim : ∀ q : Lp ℝ 2 (gibbs2DMeasure V Z_V),
      Tendsto (fun m ↦ ⟪W_seq m, q⟫_ℝ) atTop (𝓝 ⟪Wlim, q⟫_ℝ))
    {d_seq : ℕ → ℝ × ℝ → ℝ}
    (hd_weak : ∀ m, HasWeakLineDerivOn volume ⊤ (u_seq m : ℝ × ℝ → ℝ) (d_seq m) v)
    (hW_eq : ∀ m, (W_seq m : ℝ × ℝ → ℝ) =ᵐ[gibbs2DMeasure V Z_V] fun p ↦ w p * d_seq m p) :
    HasWeakLineDerivOn volume ⊤ (g : ℝ × ℝ → ℝ)
      (fun p ↦ (Wlim : ℝ × ℝ → ℝ) p * (w p)⁻¹) v := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  let μ := gibbs2DMeasure V Z_V
  have : IsFiniteMeasure μ := isFiniteMeasure_gibbs2DMeasure hV Z_V
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, ?_, ?_, fun φ ↦ ?_⟩
  · simpa using (locallyIntegrable_mul_inv_of_memLp_gibbs2D hV_cont hZ continuous_const
      (fun _ ↦ zero_lt_one) g).locallyIntegrableOn _
  · exact (locallyIntegrable_mul_inv_of_memLp_gibbs2D hV_cont hZ hw_cont hw_pos
      Wlim).locallyIntegrableOn _
  · let ρ : ℝ × ℝ → ℝ := fun p ↦ Z_V⁻¹ * Real.exp (-V p.1 p.2)
    have hρ_meas : Measurable (fun p ↦ ENNReal.ofReal (ρ p)) :=
      ENNReal.measurable_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)).measurable
    have hρ_lt : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal (ρ p) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hρ_inv : ∀ p : ℝ × ℝ, (ENNReal.ofReal (ρ p)).toReal * (Z_V * Real.exp (V p.1 p.2)) = 1 :=
      fun p ↦ by
        rw [ENNReal.toReal_ofReal (mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)).le, Real.exp_neg]
        field_simp [hZ.ne', (Real.exp_pos _).ne']
    let dφ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) := TestFunction.lineDerivCLM ℝ v φ
    have hdφ_eq : (dφ : ℝ × ℝ → ℝ) = fun p ↦ lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p v :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
    let q₁ : ℝ × ℝ → ℝ :=
      fun p ↦ Z_V * Real.exp (V p.1 p.2) * lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p v
    let q₂ : ℝ × ℝ → ℝ :=
      fun p ↦ Z_V * Real.exp (V p.1 p.2) * (w p)⁻¹ * (φ : ℝ × ℝ → ℝ) p
    have hq₁_cont : Continuous q₁ :=
      (continuous_const.mul (Real.continuous_exp.comp hV_cont)).mul (hdφ_eq ▸ dφ.continuous)
    have hq₁_supp : HasCompactSupport q₁ := (hdφ_eq ▸ dφ.hasCompactSupport).mul_left
    have hq₂_cont : Continuous q₂ :=
      ((continuous_const.mul (Real.continuous_exp.comp hV_cont)).mul
        (hw_cont.inv₀ fun p ↦ (hw_pos p).ne')).mul φ.continuous
    have hq₂_supp : HasCompactSupport q₂ := φ.hasCompactSupport.mul_left
    have hq₁_mem : MemLp q₁ 2 μ := hq₁_cont.memLp_of_hasCompactSupport hq₁_supp
    have hq₂_mem : MemLp q₂ 2 μ := hq₂_cont.memLp_of_hasCompactSupport hq₂_supp
    let Q₁ : Lp ℝ 2 μ := hq₁_mem.toLp q₁
    let Q₂ : Lp ℝ 2 μ := hq₂_mem.toLp q₂
    have hQ₁_inner : ∀ f : Lp ℝ 2 μ,
        ⟪f, Q₁⟫_ℝ = ∫ p : ℝ × ℝ, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p v • (f : ℝ × ℝ → ℝ) p ∂volume :=
      fun f ↦ by
        rw [L2.inner_def]
        have hint_eq : (∫ a : ℝ × ℝ, ⟪(f : ℝ × ℝ → ℝ) a, (Q₁ : ℝ × ℝ → ℝ) a⟫_ℝ ∂μ) =
            ∫ a : ℝ × ℝ, ⟪(f : ℝ × ℝ → ℝ) a, (Q₁ : ℝ × ℝ → ℝ) a⟫_ℝ
              ∂volume.withDensity (fun p ↦ ENNReal.ofReal (ρ p)) := by
          congr 1; exact gibbs2DMeasure_def V Z_V
        rw [hint_eq, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
        refine integral_congr_ae ?_
        filter_upwards [(volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
          hq₁_mem.coeFn_toLp] with p hp
        simp only [RCLike.inner_apply, conj_trivial]
        change (ENNReal.ofReal (ρ p)).toReal • ((Q₁ : ℝ × ℝ → ℝ) p * (f : ℝ × ℝ → ℝ) p) = _
        rw [hp, smul_eq_mul, smul_eq_mul]
        dsimp only [q₁]
        calc (ENNReal.ofReal (ρ p)).toReal *
              (Z_V * Real.exp (V p.1 p.2) * lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p v * (f : ℝ × ℝ → ℝ) p)
            = ((ENNReal.ofReal (ρ p)).toReal * (Z_V * Real.exp (V p.1 p.2))) *
                (lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p v * (f : ℝ × ℝ → ℝ) p) := by ring
          _ = lineDeriv ℝ (φ : ℝ × ℝ → ℝ) p v * (f : ℝ × ℝ → ℝ) p := by rw [hρ_inv p, one_mul]
    have hQ₂_inner : ∀ W : Lp ℝ 2 μ,
        ⟪W, Q₂⟫_ℝ =
          ∫ p : ℝ × ℝ, (φ : ℝ × ℝ → ℝ) p • ((W : ℝ × ℝ → ℝ) p * (w p)⁻¹) ∂volume := fun W ↦ by
      rw [L2.inner_def]
      have hint_eq : (∫ a : ℝ × ℝ, ⟪(W : ℝ × ℝ → ℝ) a, (Q₂ : ℝ × ℝ → ℝ) a⟫_ℝ ∂μ) =
          ∫ a : ℝ × ℝ, ⟪(W : ℝ × ℝ → ℝ) a, (Q₂ : ℝ × ℝ → ℝ) a⟫_ℝ
            ∂volume.withDensity (fun p ↦ ENNReal.ofReal (ρ p)) := by
        congr 1; exact gibbs2DMeasure_def V Z_V
      rw [hint_eq, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
      refine integral_congr_ae ?_
      filter_upwards [(volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
        hq₂_mem.coeFn_toLp] with p hp
      simp only [RCLike.inner_apply, conj_trivial]
      change (ENNReal.ofReal (ρ p)).toReal • ((Q₂ : ℝ × ℝ → ℝ) p * (W : ℝ × ℝ → ℝ) p) = _
      rw [hp, smul_eq_mul, smul_eq_mul]
      dsimp only [q₂]
      calc (ENNReal.ofReal (ρ p)).toReal *
            (Z_V * Real.exp (V p.1 p.2) * (w p)⁻¹ * (φ : ℝ × ℝ → ℝ) p * (W : ℝ × ℝ → ℝ) p)
          = ((ENNReal.ofReal (ρ p)).toReal * (Z_V * Real.exp (V p.1 p.2))) *
              ((φ : ℝ × ℝ → ℝ) p * ((W : ℝ × ℝ → ℝ) p * (w p)⁻¹)) := by ring
        _ = (φ : ℝ × ℝ → ℝ) p * ((W : ℝ × ℝ → ℝ) p * (w p)⁻¹) := by rw [hρ_inv p, one_mul]
    have hid_m : ∀ m : ℕ, ⟪u_seq m, Q₁⟫_ℝ = -⟪W_seq m, Q₂⟫_ℝ := fun m ↦ by
      rw [hQ₁_inner (u_seq m), hQ₂_inner (W_seq m),
        (hd_weak m).integral_lineDeriv_smul_eq_neg_integral_smul φ]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
        (hW_eq m)] with p hp
      rw [hp]
      simp only [smul_eq_mul]
      field_simp [(hw_pos p).ne']
    have hid_lim : ⟪g, Q₁⟫_ℝ = -⟪Wlim, Q₂⟫_ℝ :=
      tendsto_nhds_unique ((hu_lim Q₁).congr fun m ↦ hid_m m) (hW_lim Q₂).neg
    rwa [← hQ₁_inner g, ← hQ₂_inner Wlim]

private lemma mosco_subseq_extract_limit {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V)} {u₀ : Lp ℝ 2 (marginalGibbsMeasure V Z_V)}
    (hu_weak : ((liftHilbertConvergence V Z_V hV).subseq hφ).TendstoWeak u u₀)
    {dx dy : ℕ → ℝ × ℝ → ℝ}
    (hdx : ∀ k, HasWeakLineDerivOn volume ⊤ (u k : ℝ × ℝ → ℝ) (dx k) (1, 0))
    (hdy : ∀ k, HasWeakLineDerivOn volume ⊤ (u k : ℝ × ℝ → ℝ) (dy k) (0, 1))
    {GX DY : ℕ → Lp ℝ 2 (gibbs2DMeasure V Z_V)} {B : ℝ}
    (hGX_eq : ∀ k, (GX k : ℝ × ℝ → ℝ) =ᵐ[gibbs2DMeasure V Z_V] fun p ↦ σ₁ p.1 p.2 * dx k p)
    (hDY_eq : ∀ k, (DY k : ℝ × ℝ → ℝ) =ᵐ[gibbs2DMeasure V Z_V] fun p ↦ σ₂ p.1 p.2 * dy k p)
    (hGX_bdd : ∀ k, ‖GX k‖ ≤ B) (hDY_lim : Tendsto DY atTop (𝓝 0))
    {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (gxlim : Lp ℝ 2 (gibbs2DMeasure V Z_V)),
      (∀ q : Lp ℝ 2 (gibbs2DMeasure V Z_V),
        Tendsto (fun m ↦ ⟪GX (χ (ψ m)), q⟫_ℝ) atTop (𝓝 ⟪gxlim, q⟫_ℝ)) ∧
      HasWeakLineDerivOn volume ⊤ (liftEmbedding V Z_V hV u₀ : ℝ × ℝ → ℝ)
        (fun p ↦ (gxlim : ℝ × ℝ → ℝ) p * (σ₁ p.1 p.2)⁻¹) (1, 0) ∧
      HasWeakLineDerivOn volume ⊤ (liftEmbedding V Z_V hV u₀ : ℝ × ℝ → ℝ) 0 (0, 1) := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  let μ := gibbs2DMeasure V Z_V
  have : IsFiniteMeasure μ := isFiniteMeasure_gibbs2DMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let C_id := Variational.HilbertConvergence.ofLinearIsometry
    (fun _ : ℕ ↦ LinearIsometry.id (R := ℝ) (E := Lp ℝ 2 μ))
  obtain ⟨M, -, hM⟩ := hu_weak.bddAbove_norm
  obtain ⟨ψ₁, hψ₁, g, hg_weak⟩ := C_id.exists_subseq_tendstoWeak (u := fun k ↦ u (χ k))
    ⟨M, fun k ↦ hM (χ k)⟩
  obtain ⟨ψ₂, hψ₂, gxlim, hgx_weak⟩ := C_id.exists_subseq_tendstoWeak
    (u := fun j ↦ GX (χ (ψ₁ j))) ⟨B, fun j ↦ hGX_bdd (χ (ψ₁ j))⟩
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψ : StrictMono ψ := hψ₁.comp hψ₂
  have hu_lim : ∀ q : Lp ℝ 2 μ, Tendsto (fun m ↦ ⟪u (χ (ψ m)), q⟫_ℝ) atTop (𝓝 ⟪g, q⟫_ℝ) :=
    fun q ↦ (hg_weak.tendsto_inner_embed ⟨q, trivial⟩).comp hψ₂.tendsto_atTop
  have hgx_lim : ∀ q : Lp ℝ 2 μ, Tendsto (fun m ↦ ⟪GX (χ (ψ m)), q⟫_ℝ) atTop (𝓝 ⟪gxlim, q⟫_ℝ) :=
    fun q ↦ hgx_weak.tendsto_inner_embed ⟨q, trivial⟩
  have hdy_lim : ∀ q : Lp ℝ 2 μ,
      Tendsto (fun m ↦ ⟪DY (χ (ψ m)), q⟫_ℝ) atTop (𝓝 ⟪(0 : Lp ℝ 2 μ), q⟫_ℝ) := fun q ↦ by
    have hcomp := hDY_lim.comp (hχ.comp hψ).tendsto_atTop
    simpa only [Function.comp_apply] using hcomp.inner (𝕜 := ℝ) (tendsto_const_nhds (x := q))
  have hg_y_raw := weakLineDeriv_of_weak_L2_limit hV hZ hσ₂_cont (fun p ↦ hσ₂_pos p.1 p.2)
    (0, 1) hu_lim hdy_lim (fun m ↦ hdy (χ (ψ m))) (fun m ↦ hDY_eq (χ (ψ m)))
  have hg_y : HasWeakLineDerivOn volume ⊤ (g : ℝ × ℝ → ℝ) 0 (0, 1) := by
    refine hg_y_raw.congr_ae_deriv (ae_restrict_of_ae ?_)
    filter_upwards [(volume_absolutelyContinuous_gibbs2DMeasure hV_cont hZ).ae_eq
      (Lp.coeFn_zero ℝ 2 μ)] with p hp
    simp only [hp, Pi.zero_apply, zero_mul]
  obtain ⟨h, rfl⟩ := hasWeakLineDerivOn_zero_snd_implies_lift hV g hg_y
  have h_eq : h = u₀ := by
    have horth : ∀ w : Lp ℝ 2 (marginalGibbsMeasure V Z_V), ⟪h, w⟫_ℝ = ⟪u₀, w⟫_ℝ := fun w ↦ by
      have h1 : Tendsto (fun m ↦ ⟪u (χ (ψ m)), liftEmbedding V Z_V hV w⟫_ℝ) atTop
          (𝓝 ⟪u₀, w⟫_ℝ) :=
        (hu_weak.tendsto_inner_embed ⟨w, trivial⟩).comp (hχ.comp hψ).tendsto_atTop
      have h2 : Tendsto (fun m ↦ ⟪u (χ (ψ m)), liftEmbedding V Z_V hV w⟫_ℝ) atTop
          (𝓝 ⟪liftEmbedding V Z_V hV h, liftEmbedding V Z_V hV w⟫_ℝ) :=
        hu_lim (liftEmbedding V Z_V hV w)
      rw [LinearIsometry.inner_map_map] at h2
      exact (tendsto_nhds_unique h1 h2).symm
    have hdiff : ‖h - u₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, horth (h - u₀), sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  subst h_eq
  have hg_x := weakLineDeriv_of_weak_L2_limit hV hZ hσ₁_cont (fun p ↦ hσ₁_pos p.1 p.2)
    (1, 0) hu_lim hgx_lim (fun m ↦ hdx (χ (ψ m))) (fun m ↦ hGX_eq (χ (ψ m)))
  exact ⟨ψ, hψ, gxlim, hgx_lim, hg_x, hg_y⟩

/-- Mosco convergence of the 2D slow-fast Dirichlet forms `(slowFastDirichletForm (n + 1) ...)` to
`effectiveDirichletForm` along `liftHilbertConvergence`. -/
theorem slowFast_tendstoMoscoForm {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁)) :
    (liftHilbertConvergence V Z_V hV).TendstoMoscoForm
      (fun n : ℕ ↦ slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos)
      (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)) := by
  have hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2) :=
    ((isSlowFastConfining_iff V).mp hV).1.continuous
  let μ := gibbs2DMeasure V Z_V
  let μ_inf := marginalGibbsMeasure V Z_V
  let Qseq : ℕ → Variational.ClosedQuadraticForm (Lp ℝ 2 μ) := fun n ↦
    slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V hV_cont hZ
      hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos
  let Q := effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
    (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)
  let K := slowFastKolesnikovConvergence hV hZ hσ₁_cont hσ₁_pos hσ₁_int
    hσ₂_cont hσ₂_pos hZ_cont hσeff_cont
  refine Variational.mosco_of_kolesnikov K fun φ hφ u u₀ hu_weak B hu_eval ↦ ?_
  have hu_dom : ∀ k, u k ∈ (Qseq (φ k)).domain := fun k ↦
    ((Qseq (φ k)).eval_ne_top_iff (u k)).mp ((hu_eval k).trans_lt (EReal.coe_lt_top B)).ne
  have hdx_ex : ∀ k, ∃ dx dy : ℝ × ℝ → ℝ,
      HasWeakLineDerivOn volume ⊤ (u k : ℝ × ℝ → ℝ) dx (1, 0) ∧
      HasWeakLineDerivOn volume ⊤ (u k : ℝ × ℝ → ℝ) dy (0, 1) ∧
      MemLp (fun p ↦ σ₁ p.1 p.2 * dx p) 2 μ ∧
      MemLp (fun p ↦ Real.sqrt ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 * dy p) 2 μ := fun k ↦
    (mem_slowFastDirichletForm_domain_iff (u k)).mp (hu_dom k)
  choose dx dy hdx hdy hmx hmy using hdx_ex
  let GX : ℕ → Lp ℝ 2 μ := fun k ↦ (hmx k).toLp (fun p ↦ σ₁ p.1 p.2 * dx k p)
  let GY : ℕ → Lp ℝ 2 μ :=
    fun k ↦ (hmy k).toLp (fun p ↦ Real.sqrt ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 * dy k p)
  let DY : ℕ → Lp ℝ 2 μ := fun k ↦ (Real.sqrt ((φ k + 1 : ℕ) : ℝ))⁻¹ • GY k
  have hGX_eq : ∀ k, (GX k : ℝ × ℝ → ℝ) =ᵐ[μ] fun p ↦ σ₁ p.1 p.2 * dx k p :=
    fun k ↦ (hmx k).coeFn_toLp
  have hDY_eq : ∀ k, (DY k : ℝ × ℝ → ℝ) =ᵐ[μ] fun p ↦ σ₂ p.1 p.2 * dy k p := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (Real.sqrt ((φ k + 1 : ℕ) : ℝ))⁻¹ (GY k),
      (hmy k).coeFn_toLp] with p hp1 hp2
    have hs_ne : Real.sqrt ((φ k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hp1, Pi.smul_apply, smul_eq_mul, hp2]
    field_simp [hs_ne]
  have h_energy : ∀ k, ‖GX k‖ ^ 2 + ‖GY k‖ ^ 2 ≤ max B 0 := fun k ↦ by
    have hbil_le : (Qseq (φ k)).bilinear ⟨u k, hu_dom k⟩ ⟨u k, hu_dom k⟩ ≤ B := by
      have hk := hu_eval k
      rwa [(Qseq (φ k)).eval_of_mem (hu_dom k), EReal.coe_le_coe_iff] at hk
    have heq_bil : (Qseq (φ k)).bilinear ⟨u k, hu_dom k⟩ ⟨u k, hu_dom k⟩ =
        ‖GX k‖ ^ 2 + ‖GY k‖ ^ 2 := by
      rw [slowFastDirichletForm_bilinear_eq (hdx k) (hdy k) (hdx k) (hdy k)]
      have hGX2 : ‖GX k‖ ^ 2 =
          ∫ p : ℝ × ℝ, σ₁ p.1 p.2 ^ 2 * (dx k p * dx k p) ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hmx k).coeFn_toLp] with p hp
        simp only [RCLike.inner_apply, conj_trivial]
        change (GX k : ℝ × ℝ → ℝ) p * (GX k : ℝ × ℝ → ℝ) p = _
        rw [hp]; ring
      have hGY2 : ‖GY k‖ ^ 2 =
          ∫ p : ℝ × ℝ, ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 ^ 2 * (dy k p * dy k p) ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hmy k).coeFn_toLp] with p hp
        simp only [RCLike.inner_apply, conj_trivial]
        change (GY k : ℝ × ℝ → ℝ) p * (GY k : ℝ × ℝ → ℝ) p = _
        rw [hp]
        have hsq : Real.sqrt ((φ k + 1 : ℕ) : ℝ) * Real.sqrt ((φ k + 1 : ℕ) : ℝ) =
            ((φ k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
        calc (Real.sqrt ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 * dy k p) *
              (Real.sqrt ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 * dy k p)
            = (Real.sqrt ((φ k + 1 : ℕ) : ℝ) * Real.sqrt ((φ k + 1 : ℕ) : ℝ)) *
                σ₂ p.1 p.2 ^ 2 * (dy k p * dy k p) := by ring
          _ = ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 ^ 2 * (dy k p * dy k p) := by rw [hsq]
      have hi1 : Integrable (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 ^ 2 * (dx k p * dx k p)) μ := by
        refine ((hmx k).integrable_mul (hmx k)).congr ?_
        filter_upwards with p
        rw [Pi.mul_apply]
        ring
      have hi2 : Integrable
          (fun p : ℝ × ℝ ↦ ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 ^ 2 * (dy k p * dy k p)) μ := by
        refine ((hmy k).integrable_mul (hmy k)).congr ?_
        filter_upwards with p
        rw [Pi.mul_apply]
        have hsq : Real.sqrt ((φ k + 1 : ℕ) : ℝ) ^ 2 = ((φ k + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        calc (Real.sqrt ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 * dy k p) *
              (Real.sqrt ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 * dy k p)
            = Real.sqrt ((φ k + 1 : ℕ) : ℝ) ^ 2 * σ₂ p.1 p.2 ^ 2 * (dy k p * dy k p) := by ring
          _ = ((φ k + 1 : ℕ) : ℝ) * σ₂ p.1 p.2 ^ 2 * (dy k p * dy k p) := by rw [hsq]
      rw [hGX2, hGY2, ← integral_add hi1 hi2]
    linarith [le_max_left B 0]
  have hGX_bdd : ∀ k, ‖GX k‖ ≤ Real.sqrt (max B 0) := fun k ↦
    Real.le_sqrt_of_sq_le (by linarith [h_energy k, sq_nonneg ‖GY k‖])
  have hDY_lim : Tendsto DY atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ k, ‖DY k‖ ≤ Real.sqrt (max B 0 / (k + 1 : ℝ)) := fun k ↦ by
      refine Real.le_sqrt_of_sq_le ?_
      have hn_pos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by positivity
      have hk_le : (k + 1 : ℝ) ≤ ((φ k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (hφ.id_le k)
      have hGY_sq : ‖GY k‖ ^ 2 ≤ max B 0 := by linarith [h_energy k, sq_nonneg ‖GX k‖]
      have hDY_sq : ‖DY k‖ ^ 2 = ((φ k + 1 : ℕ) : ℝ)⁻¹ * ‖GY k‖ ^ 2 := by
        dsimp only [DY]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, inv_pow,
          Real.sq_sqrt (by positivity)]
      rw [hDY_sq, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right hGY_sq hn_pos.le).trans
        (div_le_div_of_nonneg_left (le_max_right B 0) (by positivity) hk_le)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle <| by
      simpa only [mul_zero, Real.sqrt_zero, div_eq_mul_inv] using
        ((tendsto_const_nhds (x := max B 0)).mul
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ by
            simp [one_div])).sqrt
  obtain ⟨_, _, gx₀, -, hgx₀_x, hgx₀_y⟩ := mosco_subseq_extract_limit hV hZ hσ₁_cont hσ₁_pos
    hσ₂_cont hσ₂_pos hφ hu_weak hdx hdy hGX_eq hDY_eq hGX_bdd hDY_lim strictMono_id
  have hu₀_dom : u₀ ∈ Q.domain := by
    refine (liftEmbedding_mem_slowFast_iff (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont hσ₁_pos
      hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont u₀).mp ?_
    rw [mem_slowFastDirichletForm_domain_iff]
    refine ⟨fun p ↦ (gx₀ : ℝ × ℝ → ℝ) p * (σ₁ p.1 p.2)⁻¹, 0, hgx₀_x, hgx₀_y, ?_, by simp⟩
    refine (Lp.memLp gx₀).ae_eq (Filter.Eventually.of_forall fun p ↦ ?_)
    field_simp [(hσ₁_pos p.1 p.2).ne']
  refine ⟨hu₀_dom, ?_⟩
  let u₀_form : Q.FormSpace := ⟨⟨u₀, hu₀_dom⟩⟩
  let u_form : ∀ k, (Qseq (φ k)).FormSpace := fun k ↦ ⟨⟨u k, hu_dom k⟩⟩
  obtain ⟨du₀, hdu₀, hmdu₀⟩ := (mem_effectiveDirichletForm_domain_iff u₀).mp hu₀_dom
  have hdu₀_loc : LocallyIntegrable du₀ volume := fun x ↦ by
    simpa only [Opens.coe_top, nhdsWithin_univ] using hdu₀.locallyIntegrableOn_deriv x (by simp)
  have hdu₀_aem : AEStronglyMeasurable du₀ μ_inf :=
    hdu₀_loc.aestronglyMeasurable.mono_ac (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
  have hmdu₀_2D : MemLp (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * du₀ p.1) 2 μ := by
    rw [memLp_iff, eLpNorm_gibbs2D_mul_fst_eq hV hZ hσ₁_cont hσ₁_int hdu₀_aem]
    exact hmdu₀.eLpNorm_lt_top
  let gxStar : Lp ℝ 2 μ := hmdu₀_2D.toLp (fun p ↦ σ₁ p.1 p.2 * du₀ p.1)
  have hu₀_comp : HasWeakLineDerivOn volume ⊤ (liftEmbedding V Z_V hV u₀ : ℝ × ℝ → ℝ)
      (fun p ↦ du₀ p.1) (1, 0) :=
    (hasWeakLineDerivOn_comp_fst hdu₀).1.congr_ae
      (ae_restrict_of_ae (liftEmbedding_ae_eq_volume hV hZ u₀).symm)
  rw [Variational.HilbertConvergence.tendstoWeak_iff_bounded_and_embed]
  refine ⟨?_, fun v ↦ ?_⟩
  · obtain ⟨M, hM₀, hM⟩ := hu_weak.bddAbove_norm
    refine ⟨Real.sqrt (M ^ 2 + max B 0), fun k ↦ Real.le_sqrt_of_sq_le ?_⟩
    rw [Variational.ClosedQuadraticForm.FormSpace.norm_sq_eq,
      Variational.ClosedQuadraticForm.FormSpace.coe_mk]
    have hbil_le : (Qseq (φ k)).bilinear (u_form k).val (u_form k).val ≤ max B 0 := by
      have hk := hu_eval k
      rw [(Qseq (φ k)).eval_of_mem (hu_dom k), EReal.coe_le_coe_iff] at hk
      exact hk.trans (le_max_left B 0)
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM k) 2) hbil_le
  · let v₀ : Q.FormSpace := (v : Q.FormSpace)
    obtain ⟨dv₀, hdv₀, hmv₀⟩ :=
      (mem_effectiveDirichletForm_domain_iff (v₀ : Lp ℝ 2 μ_inf)).mp v₀.val.2
    have hdv₀_loc : LocallyIntegrable dv₀ volume := fun x ↦ by
      simpa only [Opens.coe_top, nhdsWithin_univ] using hdv₀.locallyIntegrableOn_deriv x (by simp)
    have hdv₀_aem : AEStronglyMeasurable dv₀ μ_inf :=
      hdv₀_loc.aestronglyMeasurable.mono_ac
        (marginalGibbsMeasure_absolutelyContinuous_volume V Z_V)
    have hmv₀_2D : MemLp (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2 * dv₀ p.1) 2 μ := by
      rw [memLp_iff, eLpNorm_gibbs2D_mul_fst_eq hV hZ hσ₁_cont hσ₁_int hdv₀_aem]
      exact hmv₀.eLpNorm_lt_top
    let gv₀ : Lp ℝ 2 μ := hmv₀_2D.toLp (fun p ↦ σ₁ p.1 p.2 * dv₀ p.1)
    have hv₀_comp := hasWeakLineDerivOn_comp_fst hdv₀
    have hv₀_ae := ae_restrict_of_ae (s := ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)))
      (liftEmbedding_ae_eq_volume hV hZ (v₀ : Lp ℝ 2 μ_inf)).symm
    have hL2_lim : Tendsto (fun k ↦ ⟪u k, liftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ) atTop
        (𝓝 ⟪u₀, (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ) := hu_weak.tendsto_inner_embed ⟨v₀, trivial⟩
    have hGX_lim : Tendsto (fun k ↦ ⟪GX k, gv₀⟫_ℝ) atTop (𝓝 ⟪gxStar, gv₀⟫_ℝ) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨ρ, hρ, hnsρ⟩ := strictMono_subseq_of_tendsto_atTop hns
      obtain ⟨ψ, hψ, gxlim, hgx_lim, hgx_x, -⟩ := mosco_subseq_extract_limit hV hZ hσ₁_cont
        hσ₁_pos hσ₂_cont hσ₂_pos hφ hu_weak hdx hdy hGX_eq hDY_eq hGX_bdd hDY_lim hnsρ
      have hgx_eq : gxlim = gxStar := by
        have huniq := hgx_x.ae_eq hu₀_comp
        simp only [Opens.coe_top, Measure.restrict_univ] at huniq
        apply Lp.ext
        filter_upwards [(gibbs2DMeasure_absolutelyContinuous_volume V Z_V).ae_eq huniq,
          hmdu₀_2D.coeFn_toLp] with p hp hstar
        change (gxlim : ℝ × ℝ → ℝ) p = (gxStar : ℝ × ℝ → ℝ) p
        rw [hstar, ← hp]
        field_simp [(hσ₁_pos p.1 p.2).ne']
      refine ⟨fun m ↦ ρ (ψ m), ?_⟩
      simpa only [Function.comp_apply, hgx_eq] using hgx_lim gv₀
    have hinner_k : ∀ k : ℕ,
        ⟪u_form k, (K.formSpaceHilbertConvergence.subseq hφ).embed k v⟫_ℝ =
          ⟪u k, liftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ + ⟪GX k, gv₀⟫_ℝ := fun k ↦ by
      rw [Variational.ClosedQuadraticForm.FormSpace.inner_def]
      congr 1
      let Φv : (Qseq (φ k)).domain :=
        ⟨liftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf),
          (liftEmbedding_mem_slowFast_iff (n := φ k + 1) (hn := Nat.succ_pos (φ k)) hV hZ
            hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont
            (v₀ : Lp ℝ 2 μ_inf)).mpr v₀.val.2⟩
      have hΦv_x : HasWeakLineDerivOn volume ⊤ (Φv : ℝ × ℝ → ℝ) (fun p ↦ dv₀ p.1) (1, 0) :=
        hv₀_comp.1.congr_ae hv₀_ae
      have hΦv_y : HasWeakLineDerivOn volume ⊤ (Φv : ℝ × ℝ → ℝ) 0 (0, 1) :=
        hv₀_comp.2.congr_ae hv₀_ae
      change (Qseq (φ k)).bilinear (u_form k).val Φv = ⟪GX k, gv₀⟫_ℝ
      rw [slowFastDirichletForm_bilinear_eq (hdx k) (hdy k) hΦv_x hΦv_y, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmx k).coeFn_toLp, hmv₀_2D.coeFn_toLp] with p h1p h2p
      simp only [RCLike.inner_apply, conj_trivial, Pi.zero_apply, mul_zero, add_zero]
      change _ = (gv₀ : ℝ × ℝ → ℝ) p * (GX k : ℝ × ℝ → ℝ) p
      rw [h1p, h2p]; ring
    have hinner_0 : ⟪u₀_form, v₀⟫_ℝ = ⟪u₀, (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ + ⟪gxStar, gv₀⟫_ℝ := by
      rw [Variational.ClosedQuadraticForm.FormSpace.inner_def]
      congr 1
      rw [← projDirformagrees_bilinear (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont hσ₁_pos
        hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont u₀_form.val v₀.val]
      let Φu₀ : (slowFastDirichletForm 1 Nat.one_pos V σ₁ σ₂ Z_V hV_cont hZ
          hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).domain :=
        ⟨liftEmbedding V Z_V hV (u₀_form.val : Lp ℝ 2 μ_inf),
          (liftEmbedding_mem_slowFast_iff (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont hσ₁_pos
            hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont
            (u₀_form.val : Lp ℝ 2 μ_inf)).mpr u₀_form.val.2⟩
      let Φv₀ : (slowFastDirichletForm 1 Nat.one_pos V σ₁ σ₂ Z_V hV_cont hZ
          hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).domain :=
        ⟨liftEmbedding V Z_V hV (v₀.val : Lp ℝ 2 μ_inf),
          (liftEmbedding_mem_slowFast_iff (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont hσ₁_pos
            hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont
            (v₀.val : Lp ℝ 2 μ_inf)).mpr v₀.val.2⟩
      have hΦu₀_x : HasWeakLineDerivOn volume ⊤ (Φu₀ : ℝ × ℝ → ℝ) (fun p ↦ du₀ p.1) (1, 0) :=
        hu₀_comp
      have hΦu₀_y : HasWeakLineDerivOn volume ⊤ (Φu₀ : ℝ × ℝ → ℝ) 0 (0, 1) :=
        (hasWeakLineDerivOn_comp_fst hdu₀).2.congr_ae
          (ae_restrict_of_ae (liftEmbedding_ae_eq_volume hV hZ u₀).symm)
      have hΦv₀_x : HasWeakLineDerivOn volume ⊤ (Φv₀ : ℝ × ℝ → ℝ) (fun p ↦ dv₀ p.1) (1, 0) :=
        hv₀_comp.1.congr_ae hv₀_ae
      have hΦv₀_y : HasWeakLineDerivOn volume ⊤ (Φv₀ : ℝ × ℝ → ℝ) 0 (0, 1) :=
        hv₀_comp.2.congr_ae hv₀_ae
      change (slowFastDirichletForm 1 Nat.one_pos V σ₁ σ₂ Z_V hV_cont hZ
        hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).bilinear Φu₀ Φv₀ = _
      rw [slowFastDirichletForm_bilinear_eq hΦu₀_x hΦu₀_y hΦv₀_x hΦv₀_y, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmdu₀_2D.coeFn_toLp, hmv₀_2D.coeFn_toLp] with p h1p h2p
      simp only [RCLike.inner_apply, conj_trivial, Pi.zero_apply, mul_zero, add_zero]
      change _ = (gv₀ : ℝ × ℝ → ℝ) p * (gxStar : ℝ × ℝ → ℝ) p
      rw [h1p, h2p]; ring
    change Tendsto (fun k ↦ ⟪u_form k, (K.formSpaceHilbertConvergence.subseq hφ).embed k v⟫_ℝ)
      atTop (𝓝 ⟪u₀_form, v₀⟫_ℝ)
    simp only [hinner_k, hinner_0]
    exact hL2_lim.add hGX_lim

/-- Strong resolvent convergence for all $\alpha > 0$ along `liftHilbertConvergence`. -/
theorem slowFast_tendstoResolventStrong {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (α : ℝ) (hα : 0 < α) :
    (liftHilbertConvergence V Z_V hV).TendstoOpStrong
      (fun n : ℕ ↦ (slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).resolvent α hα)
      ((effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).resolvent α hα) := by
  have : IsFiniteMeasure (marginalGibbsMeasure V Z_V) :=
    isFiniteMeasure_marginalGibbsMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact (Variational.tendstoMoscoForm_iff_tendstoResolventStrong
    (liftHilbertConvergence V Z_V hV)
    (fun n : ℕ ↦ slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
      ((isSlowFastConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos)
    (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
      (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int))).mp
    (slowFast_tendstoMoscoForm hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont)
    α hα

/-- Strong convergence of the associated symmetric contraction semigroups for every $t > 0$ along
`liftHilbertConvergence` (Theorem `MKS`). -/
theorem slowFast_tendstoSemigroupStrong {V σ₁ σ₂ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
    (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
    (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (t : ℝ) (ht : 0 < t) :
    (liftHilbertConvergence V Z_V hV).TendstoOpStrong
      (fun n : ℕ ↦ ((slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isSlowFastConfining_iff V).mp hV).1.continuous
        hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).semigroup
          (dense_slowFastDirichletForm_domain (n := n + 1) (hn := Nat.succ_pos n) hV)).op t)
      (((effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
        (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).semigroup
          (dense_effectiveDirichletForm_domain hV hZ hZ_cont hσeff_cont
            (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int))).op t) := by
  have : IsFiniteMeasure (marginalGibbsMeasure V Z_V) :=
    isFiniteMeasure_marginalGibbsMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact (Variational.tendstoMoscoForm_iff_tendstoSemigroupStrong
    (liftHilbertConvergence V Z_V hV)
    (fun n : ℕ ↦ slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
      ((isSlowFastConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos)
    (fun n ↦ dense_slowFastDirichletForm_domain (n := n + 1) (hn := Nat.succ_pos n) hV)
    (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
      (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int))
    (dense_effectiveDirichletForm_domain hV hZ hZ_cont hσeff_cont
      (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int))).mp
    (slowFast_tendstoMoscoForm hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont)
    t ht

/-- Generator integration-by-parts consistency for `effectiveDirichletForm`: on compactly
supported smooth observables $f, g \in C_c^\infty(\mathbb{R})$, the bilinear form agrees with
$-\int_{\mathbb{R}} g(x)\,(\mathcal{L} f)(x)\,\mu_\infty(dx)$. -/
theorem effectiveDirichletForm_bilinear_contDiff_eq_neg_integral_generator
    {V σ₁ : ℝ → ℝ → ℝ} {Z_V : ℝ}
    (hV : IsSlowFastConfining V) (hZ : 0 < Z_V) (hZ_cont : Continuous (marginalPartitionZ V))
    (hσeff_cont : Continuous (effectiveSigma V σ₁))
    (hσeff_pos : ∀ x, 0 < effectiveSigma V σ₁ x)
    (hZ_c2 : ContDiff ℝ 2 (fun x ↦ -Real.log (marginalPartitionZ V x)))
    (hσ_c2 : ContDiff ℝ 2 (effectiveSigma V σ₁))
    {f g : (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont hσeff_pos).domain}
    {f₀ g₀ : ℝ → ℝ}
    (hf : (f : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) =ᵐ[marginalGibbsMeasure V Z_V] f₀)
    (hfc : HasCompactSupport f₀) (hfd : ContDiff ℝ ∞ f₀)
    (hg : (g : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) =ᵐ[marginalGibbsMeasure V Z_V] g₀)
    (hgc : HasCompactSupport g₀) (hgd : ContDiff ℝ ∞ g₀) :
    (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont hσeff_pos).bilinear f g =
      -∫ x : ℝ, g₀ x * langevin1DGenerator 1 (fun z ↦ -Real.log (marginalPartitionZ V z))
        (effectiveSigma V σ₁) f₀ x ∂(marginalGibbsMeasure V Z_V) := by
  let σeff := effectiveSigma V σ₁
  let Veff : ℝ → ℝ := fun x ↦ -Real.log (marginalPartitionZ V x)
  let w : ℝ → ℝ := fun x ↦ Z_V⁻¹ * marginalPartitionZ V x
  have hw_pos : ∀ x, 0 < w x := fun x ↦ mul_pos (inv_pos.mpr hZ) (hV.marginalPartitionZ_pos x)
  have hw_eq : w = fun x ↦ Z_V⁻¹ * Real.exp (-Veff x) := funext fun x ↦ by
    dsimp only [w, Veff]; rw [neg_neg, Real.exp_log (hV.marginalPartitionZ_pos x)]
  have hw_c2 : ContDiff ℝ 2 w := by
    rw [hw_eq]; exact contDiff_const.mul (Real.contDiff_exp.comp hZ_c2.neg)
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw_c2.continuous.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (w x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hderiv_w : ∀ x, HasDerivAt w (-deriv Veff x * w x) x := fun x ↦ by
    have hdexp := (hZ_c2.differentiable two_ne_zero x).hasDerivAt.neg.exp
    rw [hw_eq]
    convert hdexp.const_mul Z_V⁻¹ using 1
    simp only [Veff, Pi.neg_apply, neg_neg]; ring
  have h_weak_f :
      HasWeakLineDerivOn volume ⊤ ((f.val : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) : ℝ → ℝ)
        (deriv f₀) 1 := by
    have hae := (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq hf.symm
    have h1 : HasWeakLineDerivOn volume ⊤ f₀ (deriv f₀) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hfd.continuous.locallyIntegrable.locallyIntegrableOn _)
        ((hfd.continuous_deriv (by decide)).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ by
          rw [← TauCeti.lineDeriv_one (f := f₀) (x := x)]
          exact ((hfd.differentiable (by decide) x).lineDifferentiableAt).hasLineDerivAt
    exact h1.congr_ae (ae_restrict_of_ae hae)
  have h_weak_g :
      HasWeakLineDerivOn volume ⊤ ((g.val : Lp ℝ 2 (marginalGibbsMeasure V Z_V)) : ℝ → ℝ)
        (deriv g₀) 1 := by
    have hae := (volume_absolutelyContinuous_marginalGibbsMeasure hV hZ).ae_eq hg.symm
    have h1 : HasWeakLineDerivOn volume ⊤ g₀ (deriv g₀) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hgd.continuous.locallyIntegrable.locallyIntegrableOn _)
        ((hgd.continuous_deriv (by decide)).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ by
          rw [← TauCeti.lineDeriv_one (f := g₀) (x := x)]
          exact ((hgd.differentiable (by decide) x).lineDifferentiableAt).hasLineDerivAt
    exact h1.congr_ae (ae_restrict_of_ae hae)
  rw [effectiveDirichletForm_bilinear_eq h_weak_f h_weak_g, marginalGibbsMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hw_meas hlt_top,
    integral_withDensity_eq_integral_toReal_smul hw_meas hlt_top]
  have hdf_c2 : ContDiff ℝ 2 (deriv f₀) :=
    (hfd.of_le (by decide : (2 + 1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).deriv'
  have hdg_c2 : ContDiff ℝ 2 (deriv g₀) :=
    (hgd.of_le (by decide : (2 + 1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).deriv'
  have hdd_c1 : ContDiff ℝ 1 (deriv (deriv f₀)) :=
    ((hdf_c2.of_le (by decide : (1 + 1 : ℕ∞ω) ≤ 2))).deriv'
  have hfc1 : HasCompactSupport (deriv f₀) :=
    HasCompactSupport.of_support_subset_isCompact hfc fun x hx ↦ by
      by_contra hnot
      have hz : f₀ =ᶠ[𝓝 x] 0 := eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport f₀)ᶜ, (isClosed_tsupport f₀).isOpen_compl.mem_nhds hnot,
          fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      exact hx (by rw [hz.deriv_eq]; simp)
  have hL_cont : Continuous (langevin1DGenerator 1 Veff σeff f₀) := by
    simp only [langevin1DGenerator_def]
    exact ((((hσ_c2.continuous.pow 2).neg.mul (hZ_c2.continuous_deriv (by decide))).add
      ((continuous_const.mul hσ_c2.continuous).mul
        (hσ_c2.continuous_deriv (by decide)))).mul hdf_c2.continuous).add
      ((hσ_c2.continuous.pow 2).mul hdd_c1.continuous)
  have hH_deriv : ∀ x, HasDerivAt (fun y ↦ g₀ y * (w y * σeff y ^ 2 * deriv f₀ y))
      (w x * σeff x ^ 2 * deriv f₀ x * deriv g₀ x +
        g₀ x * w x * langevin1DGenerator 1 Veff σeff f₀ x) x := fun x ↦ by
    have hdσ2 : HasDerivAt (fun y ↦ σeff y ^ 2) (2 * σeff x * deriv σeff x) x := by
      convert (hσ_c2.differentiable two_ne_zero x).hasDerivAt.fun_pow 2 using 1
      simp only [Nat.cast_ofNat]; ring
    convert (hgd.differentiable (by decide) x).hasDerivAt.fun_mul
      (((hderiv_w x).fun_mul hdσ2).fun_mul
        (hdf_c2.differentiable two_ne_zero x).hasDerivAt) using 1
    simp only [langevin1DGenerator_apply]; ring
  have hH_int : Integrable (fun y ↦ g₀ y * (w y * σeff y ^ 2 * deriv f₀ y)) volume :=
    (hgd.continuous.mul ((hw_c2.continuous.mul (hσ_c2.continuous.pow 2)).mul
      hdf_c2.continuous)).integrable_of_hasCompactSupport hgc.mul_right
  have hdir_int : Integrable (fun x ↦ w x * σeff x ^ 2 * deriv f₀ x * deriv g₀ x) volume :=
    (((hw_c2.continuous.mul (hσ_c2.continuous.pow 2)).mul hdf_c2.continuous).mul
      hdg_c2.continuous).integrable_of_hasCompactSupport hfc1.mul_left.mul_right
  have hL_int : Integrable (fun x ↦ g₀ x * w x * langevin1DGenerator 1 Veff σeff f₀ x) volume :=
    ((hgd.continuous.mul hw_c2.continuous).mul hL_cont).integrable_of_hasCompactSupport
      hgc.mul_right.mul_right
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hH_deriv (hdir_int.add hL_int) hH_int
  rw [integral_add hdir_int hL_int] at hzero
  have hLHS : (∫ x : ℝ, (ENNReal.ofReal (w x)).toReal •
      (effectiveSigmaSq V σ₁ x * (deriv f₀ x * deriv g₀ x)) ∂volume) =
      ∫ x : ℝ, w x * σeff x ^ 2 * deriv f₀ x * deriv g₀ x ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul, ← effectiveSigma_sq V σ₁ x]
    dsimp only [σeff]; ring
  have hRHS : (∫ x : ℝ, (ENNReal.ofReal (w x)).toReal •
      (g₀ x * langevin1DGenerator 1 Veff σeff f₀ x) ∂volume) =
      ∫ x : ℝ, g₀ x * w x * langevin1DGenerator 1 Veff σeff f₀ x ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul]; ring
  rw [hLHS, hRHS]; linarith

/-! ### Section 4.3.7: Fast Poincaré Inequality, Quadratic Witness, and Case-1 Disproofs -/

/-- Uniform-in-$x$ fast conditional slice Poincaré inequality: every frozen fast conditional
slice measure $\mu^x$ satisfies `Measure.PoincareInequality C_P`. -/
def HasUniformFastPoincare (V : ℝ → ℝ → ℝ) (C_P : ℝ) : Prop :=
  ∀ x : ℝ, (conditionalSliceMeasure V x).PoincareInequality C_P

/-- Definitional equality for `HasUniformFastPoincare`. -/
theorem hasUniformFastPoincare_def (V : ℝ → ℝ → ℝ) (C_P : ℝ) :
    HasUniformFastPoincare V C_P =
      (∀ x : ℝ, (conditionalSliceMeasure V x).PoincareInequality C_P) := by rfl

/-- Logical characterization of `HasUniformFastPoincare`. -/
@[simp, grind =] theorem hasUniformFastPoincare_iff (V : ℝ → ℝ → ℝ) (C_P : ℝ) :
    HasUniformFastPoincare V C_P ↔
      ∀ x : ℝ, (conditionalSliceMeasure V x).PoincareInequality C_P := by rfl

/-- On the quadratic potential $V(x, y) = \frac{1}{2}(x^2 + y^2)$, every frozen conditional slice
measure $\mu^x$ is the standard 1D Gaussian `gaussianReal 0 1`. -/
theorem conditionalSliceMeasure_quadratic_eq_gaussianReal (x : ℝ) :
    conditionalSliceMeasure (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) x = gaussianReal 0 1 := by
  rw [conditionalSliceMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1
  ext y
  rw [gaussianPDF_def, gaussianPDFReal_def, marginalPartitionZ_quadratic]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1
  have hexp : Real.exp (-((x ^ 2 + y ^ 2) / 2)) =
      Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, mul_inv, mul_assoc (Real.sqrt (2 * Real.pi))⁻¹,
    ← mul_assoc (Real.exp (-x ^ 2 / 2))⁻¹, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- Every frozen conditional slice measure $\mu^x$ of $V(x, y) = \frac{1}{2}(x^2 + y^2)$
satisfies the Poincaré inequality with constant $C_P = 1$. -/
theorem poincareInequality_conditionalSliceMeasure_quadratic (x : ℝ) :
    (conditionalSliceMeasure (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) x).PoincareInequality 1 := by
  rw [conditionalSliceMeasure_quadratic_eq_gaussianReal]
  exact TauCeti.Probability.poincareInequality_gaussianReal_zero_one

/-- `HasUniformFastPoincare` holds with constant $C_P = 1$ on
$V(x, y) = \frac{1}{2}(x^2 + y^2)$. -/
theorem hasUniformFastPoincare_quadratic :
    HasUniformFastPoincare (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) 1 :=
  poincareInequality_conditionalSliceMeasure_quadratic

/-- Joint non-vacuity and full verification on the smooth uniformly elliptic confining quadratic
Gaussian witness $V(x, y) = \frac{1}{2}(x^2 + y^2)$, $\sigma_1 \equiv 1$, $\sigma_2 \equiv 1$,
$Z_V = 2\pi$: normalization, probability measure, uniform ellipticity, fast Poincaré inequality,
Mosco convergence, strong resolvent convergence, and strong semigroup convergence all hold
jointly. -/
theorem slowFast_quadratic_mosco_semigroup_witness :
    let V : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 + y ^ 2) / 2
    let σ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let σ₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let Z_V : ℝ := 2 * Real.pi
    ∃ (hV : IsSlowFastConfining V) (hZ : 0 < Z_V)
      (hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2)) (hσ₁_pos : ∀ x y, 0 < σ₁ x y)
      (hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
      (hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2)) (hσ₂_pos : ∀ x y, 0 < σ₂ x y)
      (hZ_cont : Continuous (marginalPartitionZ V))
      (hσeff_cont : Continuous (effectiveSigma V σ₁)),
      (∫ p : ℝ × ℝ, Real.exp (-V p.1 p.2) = Z_V) ∧
      IsProbabilityMeasure (gibbs2DMeasure V Z_V) ∧
      (∀ n : ℕ, 0 < n → IsUniformlyElliptic (slowFast2DVol (fun _ ↦ 1) (fun _ ↦ 1) n)) ∧
      HasUniformFastPoincare V 1 ∧
      (liftHilbertConvergence V Z_V hV).TendstoMoscoForm
        (fun n : ℕ ↦ slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
          ((isSlowFastConfining_iff V).mp hV).1.continuous
          hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos)
        (effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
          (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)) ∧
      (∀ (α : ℝ) (hα : 0 < α),
        (liftHilbertConvergence V Z_V hV).TendstoOpStrong
          (fun n : ℕ ↦ (slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
            ((isSlowFastConfining_iff V).mp hV).1.continuous
            hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).resolvent α hα)
          ((effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
            (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).resolvent α hα)) ∧
      (∀ (t : ℝ), 0 < t →
        (liftHilbertConvergence V Z_V hV).TendstoOpStrong
          (fun n : ℕ ↦ ((slowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
            ((isSlowFastConfining_iff V).mp hV).1.continuous
            hZ hσ₁_cont hσ₁_pos hσ₂_cont hσ₂_pos).semigroup
              (dense_slowFastDirichletForm_domain (n := n + 1) (hn := Nat.succ_pos n) hV)).op t)
          (((effectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hσeff_cont
            (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int)).semigroup
              (dense_effectiveDirichletForm_domain hV hZ hZ_cont hσeff_cont
                (effectiveSigma_pos hV hσ₁_cont hσ₁_pos hσ₁_int))).op t)) := by
  intro V σ₁ σ₂ Z_V
  have hV : IsSlowFastConfining V := isSlowFastConfining_quadratic
  have hZ : 0 < Z_V := by dsimp [Z_V]; positivity
  have hσ₁_cont : Continuous (fun p : ℝ × ℝ ↦ σ₁ p.1 p.2) := continuous_const
  have hσ₁_pos : ∀ x y, 0 < σ₁ x y := fun _ _ ↦ zero_lt_one
  have hσ₁_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume :=
    fun x ↦ by simpa [σ₁] using ((isSlowFastConfining_iff V).mp hV).2.2 x
  have hσ₂_cont : Continuous (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2) := continuous_const
  have hσ₂_pos : ∀ x y, 0 < σ₂ x y := fun _ _ ↦ zero_lt_one
  have hZ_eq : marginalPartitionZ V = fun x ↦ Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) :=
    funext marginalPartitionZ_quadratic
  have hZ_cont : Continuous (marginalPartitionZ V) := by
    rw [hZ_eq]
    exact continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))
  have hσeff_eq : effectiveSigma V σ₁ = fun _ ↦ 1 := funext fun x ↦ by
    rw [effectiveSigma_apply, effectiveSigmaSq_quadratic, Real.sqrt_one]
  have hσeff_cont : Continuous (effectiveSigma V σ₁) := by rw [hσeff_eq]; exact continuous_const
  refine ⟨hV, hZ, hσ₁_cont, hσ₁_pos, hσ₁_int, hσ₂_cont, hσ₂_pos, hZ_cont, hσeff_cont, ?_⟩
  have hnormZ : ∫ p : ℝ × ℝ, Real.exp (-V p.1 p.2) = Z_V := by
    have hprod : (fun p : ℝ × ℝ ↦ Real.exp (-V p.1 p.2)) =
        fun p : ℝ × ℝ ↦ Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) :=
      funext fun p ↦ by dsimp [V]; rw [← Real.exp_add]; congr 1; ring
    rw [Measure.volume_eq_prod, hprod,
      integral_prod_mul (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2))]
    have hg : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
      rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
    rw [hg, Real.mul_self_sqrt (by positivity)]
  have hprob : IsProbabilityMeasure (gibbs2DMeasure V Z_V) := by
    rw [← hnormZ]; exact isProbabilityMeasure_gibbs2DMeasure hV
  refine ⟨hnormZ, hprob, fun n hn ↦
      isUniformlyElliptic_slowFast2DVol hn zero_lt_one (fun _ ↦ by norm_num),
    hasUniformFastPoincare_quadratic,
    slowFast_tendstoMoscoForm hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos hZ_cont hσeff_cont,
    fun α hα ↦ slowFast_tendstoResolventStrong hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
      hZ_cont hσeff_cont α hα,
    fun t ht ↦ slowFast_tendstoSemigroupStrong hV hZ hσ₁_cont hσ₁_pos hσ₁_int hσ₂_cont hσ₂_pos
      hZ_cont hσeff_cont t ht⟩

/-- Case-1 disproof of the $\sqrt{n}$ diffusion-matrix entry typo: for $n = 2$ and
$\sigma_1 \equiv \sigma_2 \equiv 1$, the $(1, 1)$-entry of $M_n = \sigma_n \sigma_n^\top$ is $2$,
not $\sqrt{2}$. -/
theorem not_diffusionMatrix_slowFast2DVol_sqrt_n (x : Fin 2 → ℝ) :
    diffusionMatrix (slowFast2DVol (fun _ ↦ 1) (fun _ ↦ 1) 2) x 1 1 ≠
      Real.sqrt 2 * 1 ^ 2 := by
  rw [diffusionMatrix_slowFast2DVol]
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, one_pow, mul_one, Nat.cast_ofNat]
  intro h
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
  norm_num [Real.sq_sqrt zero_le_two] at hsq

/-- Effective 1D differential operator with the erroneous $-\bar{\sigma}_1^2 \partial_x \ln Z_V$
drift sign from Section 4.3. -/
noncomputable def paperEffectiveGenerator (V σ₁ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-effectiveSigmaSq V σ₁ x * deriv (fun z ↦ Real.log (marginalPartitionZ V z)) x +
      deriv (effectiveSigmaSq V σ₁) x) * deriv f x +
    effectiveSigmaSq V σ₁ x * deriv (deriv f) x

/-- Definitional function equality for `paperEffectiveGenerator`. -/
theorem paperEffectiveGenerator_def (V σ₁ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    paperEffectiveGenerator V σ₁ f = fun x ↦
      (-effectiveSigmaSq V σ₁ x * deriv (fun z ↦ Real.log (marginalPartitionZ V z)) x +
          deriv (effectiveSigmaSq V σ₁) x) * deriv f x +
        effectiveSigmaSq V σ₁ x * deriv (deriv f) x := by rfl

/-- Pointwise evaluation of `paperEffectiveGenerator`. -/
@[simp, grind =] theorem paperEffectiveGenerator_apply (V σ₁ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paperEffectiveGenerator V σ₁ f x =
      (-effectiveSigmaSq V σ₁ x * deriv (fun z ↦ Real.log (marginalPartitionZ V z)) x +
          deriv (effectiveSigmaSq V σ₁) x) * deriv f x +
        effectiveSigmaSq V σ₁ x * deriv (deriv f) x := by rfl

/-- Case-1 disproof of the negative $-\bar{\sigma}_1^2 \partial_x \ln Z_V$ drift sign in the
effective generator: on the smooth uniformly elliptic confining quadratic witness at $x = 1$ and
$f = \mathrm{id}$, `paperEffectiveGenerator` evaluates to $+1 \neq -1$, disagreeing with both the
effective Itô generator and the repaired 1D Klimontovich generator. -/
theorem not_paperEffectiveGenerator_eq_effective :
    let V : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 + y ^ 2) / 2
    let σ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsSlowFastConfining V ∧
      IsUniformlyElliptic (slowFast2DVol (fun _ ↦ 1) (fun _ ↦ 1) 1) ∧
      paperEffectiveGenerator V σ₁ id 1 ≠
        diffusionGenerator (effectiveDrift V σ₁)
          (fun z ↦ 2 * effectiveSigma V σ₁ z ^ 2) id 1 := by
  refine ⟨isSlowFastConfining_quadratic,
    isUniformlyElliptic_slowFast2DVol Nat.one_pos zero_lt_one (fun _ ↦ by norm_num), ?_⟩
  have hZ_eq : marginalPartitionZ (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) =
      fun z ↦ Real.sqrt (2 * Real.pi) * Real.exp (-z ^ 2 / 2) :=
    funext marginalPartitionZ_quadratic
  have hZ_deriv : HasDerivAt (marginalPartitionZ (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2))
      (-1 * marginalPartitionZ (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) 1) 1 := by
    rw [hZ_eq]
    have hd_pow : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-1) 1 := by
      convert (((hasDerivAt_pow 2 (1 : ℝ)).neg).div_const 2) using 1; ring
    convert (HasDerivAt.exp hd_pow).const_mul (Real.sqrt (2 * Real.pi)) using 1; ring
  have hZ_pos := isSlowFastConfining_quadratic.marginalPartitionZ_pos 1
  have hlog_deriv := (HasDerivAt.log hZ_deriv hZ_pos.ne').deriv
  have hσ_eq : effectiveSigmaSq (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) (fun _ _ ↦ 1) =
      fun _ ↦ (1 : ℝ) := funext effectiveSigmaSq_quadratic
  rw [paperEffectiveGenerator_apply, diffusionGenerator_apply, hσ_eq, deriv_const,
    effectiveDrift_quadratic, hlog_deriv, deriv_id (1 : ℝ),
    show deriv (deriv (id : ℝ → ℝ)) 1 = 0 by
      rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext deriv_id, deriv_const]]
  field_simp [hZ_pos.ne']
  norm_num

end Papers.arxiv_2511_03347
end
