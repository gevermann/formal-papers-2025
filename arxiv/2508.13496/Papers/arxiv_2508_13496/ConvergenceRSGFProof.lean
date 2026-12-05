module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13496.ConvergenceRSGF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# High-Probability Convergence of Randomized-Smoothing Gradient-Free Optimization (`RS-GF`)

Formalizes the main high-probability convergence theorem (`thm:result_sgd`, Appendix D.3) for
Algorithm 1 (`RS-GF`) of Xia, Lin, and Deng (`arXiv:2508.13496`) under standard Lean axioms,
for both the proof-consistent step-size schedule `rsgfStepSize` and the literal displayed step-size
schedule `rsgfStepSizeLiteral` across all dimensions `1 ≤ finrank ℝ E`.

## Main declarations

* `rsgf_high_prob_convergence`: high-probability `2 Δ`-sublevel invariance and path-averaged
  squared gradient bound via maximal Freedman martingale concentration (`lem:bernstein_lemma`).
* `rsgf_high_prob_convergence_literal`: full-dimension (`1 ≤ finrank ℝ E`) high-probability
  convergence theorem for the literal displayed schedule `rsgfStepSizeLiteral` via spherical
  Lipschitz concentration (`measureReal_twoPointEstimator_norm_ge_le_of_chi`) and a union bound
  over step-radius exceedance events.

## Source correspondence

`main.tex` (`arXiv:2508.13496`): Section 4.1
(`\label{thm:result_sgd}`) and Appendix D.3 (`\label{sec:sgd}`, `\label{eq:descent_one_step_re}`,
`\label{eq:sum_main_re}`, `\label{eq:sum_main_bound_re}`, `\label{eq:bounds_B}`,
`\label{eq:bernstein_bound}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set TauCeti
  TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Main High-Probability Convergence Theorem (`RS-GF`) -/

section ConvergenceProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_sphere_twoPoint {f : E → ℝ} (hf : Continuous f) (δ : ℝ) (z : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦
      NonsmoothOptimization.twoPointEstimator f δ z (u : E)) := by
  have hfn : (fun u : sphere (0 : E) 1 ↦
      NonsmoothOptimization.twoPointEstimator f δ z (u : E)) = fun u : sphere (0 : E) 1 ↦
      ((Module.finrank ℝ E : ℝ) / (2 * δ)) •
        ((f (z + δ • (u : E)) - f (z - δ • (u : E))) • (u : E)) := by
    ext u; exact NonsmoothOptimization.twoPointEstimator_def f δ _ _
  rw [hfn]
  exact continuous_const.smul
    (((hf.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).sub
      (hf.comp (continuous_const.sub (continuous_const.smul continuous_subtype_val)))).smul
      continuous_subtype_val)

private lemma integral_norm_gradient_sub_twoPointEstimator_sq_le
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (z : E) :
    ∫ u : sphere (0 : E) 1,
        ‖gradient (NonsmoothOptimization.ballSmoothedFun δ f) z -
          NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2
        ∂uniformSphereMeasure E ≤
      estimatorSigmaSq (Module.finrank ℝ E) δ α β z := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set a := gradient (NonsmoothOptimization.ballSmoothedFun δ f) z
  have hg_int := NonsmoothOptimization.integrable_twoPointEstimator hf.locallyLipschitz.continuous
    δ z
  have hg_sq := NonsmoothOptimization.integrable_norm_twoPointEstimator_sq
    hf.locallyLipschitz.continuous δ z
  let hL : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E a
  have hinner_int : Integrable (fun u : sphere (0 : E) 1 ↦
      2 * ⟪a, NonsmoothOptimization.twoPointEstimator f δ z (u : E)⟫) (uniformSphereMeasure E) :=
    (hL.integrable_comp hg_int).const_mul 2
  have hinner_eq : ∫ u : sphere (0 : E) 1,
      2 * ⟪a, NonsmoothOptimization.twoPointEstimator f δ z (u : E)⟫ ∂uniformSphereMeasure E =
      2 * ‖a‖ ^ 2 := by
    rw [integral_const_mul]
    change 2 * ∫ u : sphere (0 : E) 1, hL (NonsmoothOptimization.twoPointEstimator f δ z (u : E))
      ∂uniformSphereMeasure E = _
    rw [hL.integral_comp_comm hg_int, integral_twoPointEstimator_eq_gradient hf hδ z]
    change 2 * ⟪a, a⟫ = 2 * ‖a‖ ^ 2; rw [real_inner_self_eq_norm_sq]
  have hexpand : (fun u : sphere (0 : E) 1 ↦
      ‖a - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2) =
      fun u : sphere (0 : E) 1 ↦
        (‖a‖ ^ 2 - 2 * ⟪a, NonsmoothOptimization.twoPointEstimator f δ z (u : E)⟫) +
          ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2 := by
    ext u; rw [norm_sub_sq_real]
  have hsub_int : Integrable (fun u : sphere (0 : E) 1 ↦
      ‖a‖ ^ 2 - 2 * ⟪a, NonsmoothOptimization.twoPointEstimator f δ z (u : E)⟫)
      (uniformSphereMeasure E) := (integrable_const (‖a‖ ^ 2)).sub hinner_int
  rw [hexpand, integral_add hsub_int hg_sq,
    integral_sub (integrable_const (‖a‖ ^ 2)) hinner_int, integral_const, probReal_univ,
    one_smul, hinner_eq]
  linarith [integral_norm_twoPointEstimator_sq_le_sigmaSq h1 hf hδ z, sq_nonneg ‖a‖]

private lemma rsgf_martingale_step_bounds (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ p : ℝ} {T : ℕ} (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ)
    (hΔ_pos : 0 < Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT2 : 2 ≤ T)
    {rad : E → ℝ} (hrad_nn : ∀ z, 0 ≤ rad z) (z : E) :
    let fδ := NonsmoothOptimization.ballSmoothedFun δ f
    let L_p := Real.log (2 * (T : ℝ) / p)
    let η := stepFactorWithRadius c δ Δ α β rad z / (L_p * Real.sqrt (T : ℝ))
    (∀ u : sphere (0 : E) 1,
      |η * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E), gradient fδ z⟫| ≤
        Δ / (2 * L_p)) ∧
    (∫ u : sphere (0 : E) 1,
      η * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E), gradient fδ z⟫
      ∂uniformSphereMeasure E = 0) ∧
    (∫ u : sphere (0 : E) 1,
      (η * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E), gradient fδ z⟫)
        ^ 2 ∂uniformSphereMeasure E ≤
      Δ ^ 2 / (24 * L_p * (T : ℝ))) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set fδ := NonsmoothOptimization.ballSmoothedFun δ f
  set L_p := Real.log (2 * (T : ℝ) / p)
  set C := stepFactorWithRadius c δ Δ α β rad z
  set η := C / (L_p * Real.sqrt (T : ℝ))
  have hLp_gt1 : 1 < L_p := by linarith [nine_eighths_lt_log_two_mul_div hp hT2]
  have hLp_pos : 0 < L_p := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtT_ge1 : 1 ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))
  have hC_pos : 0 < C :=
    stepFactorWithRadius_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ_pos hmod_pos hrad_nn z
  have hη_pos : 0 < η := div_pos hC_pos (mul_pos hLp_pos (Real.sqrt_pos.2 hT_pos))
  refine ⟨fun u ↦ ?_, ?_, ?_⟩
  · set c3 := α z + β z (3 * δ)
    have hc3_pos : 0 < c3 := mod_three_pos hf hδ hmod_pos z
    have hβ : β z δ ≤ β z (3 * δ) :=
      hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)
    have hgrad_le : ‖gradient fδ z‖ ≤ c3 := by linarith [norm_gradient_ballSmoothedFun_le hf hδ z]
    have hest_le : ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ≤
        (Module.finrank ℝ E : ℝ) * c3 := norm_twoPointEstimator_le_three_delta hf hδ z u.2
    have hdiff_le : ‖gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ≤
        ((Module.finrank ℝ E : ℝ) + 1) * c3 := (norm_sub_le _ _).trans (by linarith)
    have hinner_le : |⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
        gradient fδ z⟫| ≤ ((Module.finrank ℝ E : ℝ) + 1) * (c3 + 1) ^ 2 := by
      have h1' := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hdiff_le hgrad_le (norm_nonneg _) (by positivity))
      nlinarith
    have hC1 : C ≤ Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (c3 + 1) ^ 2) := by
      dsimp only [C]; rw [stepFactorWithRadius_apply]; exact min_le_left _ _
    have hη_le : η ≤ Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (c3 + 1) ^ 2 * L_p) := by
      calc η = C / (L_p * Real.sqrt (T : ℝ)) := rfl
        _ ≤ C / L_p := div_le_div_of_nonneg_left hC_pos.le hLp_pos
            (le_mul_of_one_le_right hLp_pos.le hsqrtT_ge1)
        _ ≤ (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (c3 + 1) ^ 2)) / L_p :=
            div_le_div_of_nonneg_right hC1 hLp_pos.le
        _ = Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (c3 + 1) ^ 2 * L_p) := by rw [div_div]
    rw [abs_mul, abs_of_pos hη_pos]
    calc η * |⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
          gradient fδ z⟫|
        ≤ (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (c3 + 1) ^ 2 * L_p)) *
            (((Module.finrank ℝ E : ℝ) + 1) * (c3 + 1) ^ 2) :=
          mul_le_mul hη_le hinner_le (abs_nonneg _) (by positivity)
      _ = Δ / (2 * L_p) := by field_simp [(by positivity : (0 : ℝ) < c3 + 1).ne']
  · rw [integral_const_mul]
    have hg_int := NonsmoothOptimization.integrable_twoPointEstimator
      hf.locallyLipschitz.continuous δ z
    let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E (gradient fδ z)
    have hsymm (u : sphere (0 : E) 1) :
        ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E), gradient fδ z⟫ =
          L (gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)) :=
      real_inner_comm _ _
    have hdiff_int : Integrable (fun u : sphere (0 : E) 1 ↦
        gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E))
        (uniformSphereMeasure E) := (integrable_const (gradient fδ z)).sub hg_int
    simp_rw [hsymm]
    rw [L.integral_comp_comm hdiff_int, integral_sub (integrable_const _) hg_int, integral_const,
      probReal_univ, one_smul, integral_twoPointEstimator_eq_gradient hf hδ z, sub_self, map_zero,
      mul_zero]
  · have hψ_cont : Continuous (fun u : sphere (0 : E) 1 ↦
        (η * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
          gradient fδ z⟫) ^ 2) :=
      (continuous_const.mul ((continuous_const.sub
        (continuous_sphere_twoPoint hf.locallyLipschitz.continuous δ z)).inner
        continuous_const)).pow 2
    have hψ_int : Integrable (fun u : sphere (0 : E) 1 ↦
        (η * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
          gradient fδ z⟫) ^ 2) (uniformSphereMeasure E) := by
      obtain ⟨M, hM⟩ := (isCompact_iff_isCompact_univ.1
        (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hψ_cont.continuousOn
      exact Integrable.of_bound hψ_cont.aestronglyMeasurable M
        (Eventually.of_forall fun u ↦ hM u trivial)
    have hdom_cont : Continuous (fun u : sphere (0 : E) 1 ↦
        (η ^ 2 * ‖gradient fδ z‖ ^ 2) *
          ‖gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2) :=
      continuous_const.mul ((continuous_const.sub
        (continuous_sphere_twoPoint hf.locallyLipschitz.continuous δ z)).norm.pow 2)
    have hdom_int : Integrable (fun u : sphere (0 : E) 1 ↦
        (η ^ 2 * ‖gradient fδ z‖ ^ 2) *
          ‖gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2)
        (uniformSphereMeasure E) := by
      obtain ⟨M, hM⟩ := (isCompact_iff_isCompact_univ.1
        (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hdom_cont.continuousOn
      exact Integrable.of_bound hdom_cont.aestronglyMeasurable M
        (Eventually.of_forall fun u ↦ hM u trivial)
    have hpt (u : sphere (0 : E) 1) :
        (η * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
            gradient fδ z⟫) ^ 2 ≤
          (η ^ 2 * ‖gradient fδ z‖ ^ 2) *
            ‖gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2 := by
      rw [mul_pow, ← sq_abs ⟪_, _⟫]
      have hcs : |⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
          gradient fδ z⟫| ^ 2 ≤
          ‖gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2 *
            ‖gradient fδ z‖ ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq (mul_pow _ _ 2)
      nlinarith [sq_nonneg η]
    have hint_le : ∫ u : sphere (0 : E) 1,
        (η * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
          gradient fδ z⟫) ^ 2 ∂uniformSphereMeasure E ≤
        (η ^ 2 * ‖gradient fδ z‖ ^ 2) * estimatorSigmaSq (Module.finrank ℝ E) δ α β z := by
      calc _ ≤ ∫ u : sphere (0 : E) 1, (η ^ 2 * ‖gradient fδ z‖ ^ 2) *
              ‖gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2
              ∂uniformSphereMeasure E := integral_mono hψ_int hdom_int hpt
        _ = (η ^ 2 * ‖gradient fδ z‖ ^ 2) * ∫ u : sphere (0 : E) 1,
              ‖gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ^ 2
              ∂uniformSphereMeasure E := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
              (integral_norm_gradient_sub_twoPointEstimator_sq_le h1 hf hδ z) (by positivity)
    set σ := Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β z)
    set c1 := α z + β z δ
    have hσc1_pos : 0 < σ * c1 :=
      mul_pos (Real.sqrt_pos.2 (estimatorSigmaSq_pos h1 hf hδ hmod_pos z)) (hmod_pos z)
    have hC2 : C ≤ Real.sqrt 6 / 12 * (Δ / (σ * c1)) := by
      dsimp only [C]; rw [stepFactorWithRadius_apply]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hC2_mul : C * (σ * c1) ≤ Real.sqrt 6 / 12 * Δ := by
      have hm := mul_le_mul_of_nonneg_right hC2 hσc1_pos.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hσc1_pos.ne'] at hm
    have hC2_sq : C ^ 2 * estimatorSigmaSq (Module.finrank ℝ E) δ α β z * c1 ^ 2 ≤ Δ ^ 2 / 24 := by
      have hsq := pow_le_pow_left₀ (by positivity) hC2_mul 2
      have hrhs : (Real.sqrt 6 / 12 * Δ) ^ 2 = Δ ^ 2 / 24 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (estimatorSigmaSq_nonneg _ _ _ _ _), hrhs] at hsq
      linarith
    have hgrad_sq : ‖gradient fδ z‖ ^ 2 ≤ c1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_ballSmoothedFun_le hf hδ z) 2
    have hη_sq : η ^ 2 = C ^ 2 / (L_p ^ 2 * (T : ℝ)) := by
      dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hT_pos.le]
    calc _ ≤ (η ^ 2 * c1 ^ 2) * estimatorSigmaSq (Module.finrank ℝ E) δ α β z :=
          hint_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_sq
            (sq_nonneg _)) (estimatorSigmaSq_nonneg _ _ _ _ _))
      _ = (C ^ 2 * estimatorSigmaSq (Module.finrank ℝ E) δ α β z * c1 ^ 2) /
            (L_p ^ 2 * (T : ℝ)) := by rw [hη_sq]; ring
      _ ≤ (Δ ^ 2 / 24) / (L_p ^ 2 * (T : ℝ)) := div_le_div_of_nonneg_right hC2_sq (by positivity)
      _ ≤ (Δ ^ 2 / 24) / (L_p * (T : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (by nlinarith) hT_pos.le)
      _ = Δ ^ 2 / (24 * L_p * (T : ℝ)) := by ring

private lemma rsgf_one_step_descent_bound (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ p : ℝ} {T : ℕ} (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ)
    (hΔ_pos : 0 < Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT2 : 2 ≤ T)
    {rad : E → ℝ} (hrad_nn : ∀ z, 0 ≤ rad z) (z : E) {w : E} (hw : w ∈ sphere (0 : E) 1)
    (hrad_le : (stepFactorWithRadius c δ Δ α β rad z /
      (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ))) *
      ‖NonsmoothOptimization.twoPointEstimator f δ z w‖ ≤ max (2 * δ) (rad z)) :
    let fδ := NonsmoothOptimization.ballSmoothedFun δ f
    let η := stepFactorWithRadius c δ Δ α β rad z /
      (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ))
    let g := NonsmoothOptimization.twoPointEstimator f δ z w
    fδ (z - η • g) - fδ z + η * ‖gradient fδ z‖ ^ 2 ≤
      η * ⟪gradient fδ z - g, gradient fδ z⟫ + Δ / (2 * (T : ℝ)) := by
  set fδ := NonsmoothOptimization.ballSmoothedFun δ f
  set L_p := Real.log (2 * (T : ℝ) / p)
  set C := stepFactorWithRadius c δ Δ α β rad z
  set η := C / (L_p * Real.sqrt (T : ℝ))
  set g := NonsmoothOptimization.twoPointEstimator f δ z w
  have hLp_gt1 : 1 < L_p := by linarith [nine_eighths_lt_log_two_mul_div hp hT2]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hC_pos : 0 < C :=
    stepFactorWithRadius_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ_pos hmod_pos hrad_nn z
  have hη_pos : 0 < η := div_pos hC_pos (mul_pos (by linarith) (Real.sqrt_pos.2 hT_pos))
  have hdesc := ballSmoothedFun_le_descent hf hc hδ z (z - η • g)
  have hdiff : (z - η • g) - z = -(η • g) := by abel
  have hnorm : ‖(z - η • g) - z‖ = η * ‖g‖ := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
  have hinner : ⟪gradient fδ z, (z - η • g) - z⟫ =
      -η * ‖gradient fδ z‖ ^ 2 + η * ⟪gradient fδ z - g, gradient fδ z⟫ := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm g (gradient fδ z)]
    ring
  have hquad : localSmoothness c δ α β z (η * ‖g‖) / 2 * (η * ‖g‖) ^ 2 ≤ Δ / (2 * (T : ℝ)) := by
    set c3 := α z + β z (3 * δ)
    have hc3_pos : 0 < c3 := mod_three_pos hf hδ hmod_pos z
    have hdc3_pos : 0 < (Module.finrank ℝ E : ℝ) * c3 :=
      mul_pos (Nat.cast_pos.2 (by omega)) hc3_pos
    have hℓ_pos := localSmoothness_pos h1 hf (zero_lt_one.trans_le hc) hδ (hrad_nn z) hmod_pos z
    have hC3 : C ≤ 1 / ((Module.finrank ℝ E : ℝ) * c3) *
        Real.sqrt (Δ / localSmoothness c δ α β z (rad z)) := by
      dsimp only [C]; rw [stepFactorWithRadius_apply]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hC3_mul : C * ((Module.finrank ℝ E : ℝ) * c3) ≤
        Real.sqrt (Δ / localSmoothness c δ α β z (rad z)) := by
      have hm := mul_le_mul_of_nonneg_right hC3 hdc3_pos.le
      rwa [one_div_mul_eq_div, div_mul_cancel₀ _ hdc3_pos.ne'] at hm
    have hC3_sq : C ^ 2 * ((Module.finrank ℝ E : ℝ) * c3) ^ 2 *
        localSmoothness c δ α β z (rad z) ≤ Δ := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hC_pos.le hdc3_pos.le) hC3_mul 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg hΔ_pos.le hℓ_pos.le)] at hsq
      exact (le_div_iff₀ hℓ_pos).1 hsq
    have hη_sq : η ^ 2 = C ^ 2 / (L_p ^ 2 * (T : ℝ)) := by
      dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hT_pos.le]
    have hLp2 : 1 ≤ L_p ^ 2 := by nlinarith
    rcases le_or_gt (η * ‖g‖) (rad z) with hle_rad | hgt_rad
    · have hℓ_mono :
          localSmoothness c δ α β z (η * ‖g‖) ≤ localSmoothness c δ α β z (rad z) :=
        monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ z
          (mul_nonneg hη_pos.le (norm_nonneg _)) (hrad_nn z) hle_rad
      have hg_sq : ‖g‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) * c3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_twoPointEstimator_le_three_delta hf hδ z hw) 2
      have hℓ_nn : 0 ≤ localSmoothness c δ α β z (rad z) / 2 := by positivity
      calc localSmoothness c δ α β z (η * ‖g‖) / 2 * (η * ‖g‖) ^ 2
          ≤ localSmoothness c δ α β z (rad z) / 2 *
              (η ^ 2 * ((Module.finrank ℝ E : ℝ) * c3) ^ 2) := by
            rw [mul_pow]
            exact mul_le_mul (div_le_div_of_nonneg_right hℓ_mono zero_le_two)
              (mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)) (by positivity) hℓ_nn
        _ = (C ^ 2 * ((Module.finrank ℝ E : ℝ) * c3) ^ 2 *
              localSmoothness c δ α β z (rad z)) / (2 * L_p ^ 2 * (T : ℝ)) := by
            rw [hη_sq]; ring
        _ ≤ Δ / (2 * L_p ^ 2 * (T : ℝ)) := div_le_div_of_nonneg_right hC3_sq (by positivity)
        _ ≤ Δ / (2 * (T : ℝ)) :=
            div_le_div_of_nonneg_left hΔ_pos.le (by positivity) (by nlinarith [hLp2])
    · have hle_2δ : η * ‖g‖ ≤ 2 * δ :=
        (le_max_iff.1 hrad_le).resolve_right (not_le_of_gt hgt_rad)
      have hℓ_mono :
          localSmoothness c δ α β z (η * ‖g‖) ≤ localSmoothness c δ α β z (2 * δ) :=
        monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ z
          (mul_nonneg hη_pos.le (norm_nonneg _)) (mem_Ici.2 (by positivity)) hle_2δ
      set c1 := α z + β z δ
      have hc1_pos : 0 < c1 := hmod_pos z
      have hc1_le_c3 : c1 ≤ c3 := add_le_add_right
        (hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)) _
      have hβ_rad : β z δ ≤ β z (rad z + δ) :=
        hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (add_nonneg (hrad_nn z) hδ.le))
          (by linarith [hrad_nn z])
      have hℓ_rel : c1 ^ 2 * localSmoothness c δ α β z (2 * δ) ≤
          c3 ^ 2 * localSmoothness c δ α β z (rad z) := by
        rw [localSmoothness_def, localSmoothness_def, show 2 * δ + δ = 3 * δ by ring,
          show 2 * α z + β z δ + β z (3 * δ) = c1 + c3 by dsimp only [c1, c3]; ring]
        have hsum_le : 2 * c1 ≤ 2 * α z + β z δ + β z (rad z + δ) := by
          dsimp only [c1]; linarith
        have hpoly_id : c3 ^ 2 * (2 * c1) - c1 ^ 2 * (c1 + c3) =
            c1 * (c3 - c1) * (2 * c3 + c1) := by ring
        have hpoly : c1 ^ 2 * (c1 + c3) ≤ c3 ^ 2 * (2 * c1) :=
          sub_nonneg.1 (hpoly_id ▸ mul_nonneg (mul_nonneg hc1_pos.le (sub_nonneg.2 hc1_le_c3))
            (by linarith))
        have hnum : c1 ^ 2 * (c1 + c3) ≤ c3 ^ 2 * (2 * α z + β z δ + β z (rad z + δ)) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg c3))
        have hscale : 0 ≤ c * Real.sqrt (Module.finrank ℝ E) / (2 * δ) := by positivity
        have hscaled := mul_le_mul_of_nonneg_left hnum hscale
        calc c1 ^ 2 * (c * Real.sqrt (Module.finrank ℝ E) * (c1 + c3) / (2 * δ))
            = (c * Real.sqrt (Module.finrank ℝ E) / (2 * δ)) * (c1 ^ 2 * (c1 + c3)) := by ring
          _ ≤ (c * Real.sqrt (Module.finrank ℝ E) / (2 * δ)) *
                (c3 ^ 2 * (2 * α z + β z δ + β z (rad z + δ))) := hscaled
          _ = c3 ^ 2 * (c * Real.sqrt (Module.finrank ℝ E) *
                (2 * α z + β z δ + β z (rad z + δ)) / (2 * δ)) := by ring
      have hg_sq : ‖g‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) * c1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_twoPointEstimator_le hf hδ z hw) 2
      have hℓ_2δ_pos := localSmoothness_pos (r := 2 * δ) h1 hf (zero_lt_one.trans_le hc) hδ
        (by positivity) hmod_pos z
      have hℓ_2δ_nn : 0 ≤ localSmoothness c δ α β z (2 * δ) / 2 := by positivity
      calc localSmoothness c δ α β z (η * ‖g‖) / 2 * (η * ‖g‖) ^ 2
          ≤ localSmoothness c δ α β z (2 * δ) / 2 *
              (η ^ 2 * ((Module.finrank ℝ E : ℝ) * c1) ^ 2) := by
            rw [mul_pow]
            exact mul_le_mul (div_le_div_of_nonneg_right hℓ_mono zero_le_two)
              (mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)) (by positivity) hℓ_2δ_nn
        _ = η ^ 2 * (Module.finrank ℝ E : ℝ) ^ 2 *
              (c1 ^ 2 * localSmoothness c δ α β z (2 * δ)) / 2 := by ring
        _ ≤ η ^ 2 * (Module.finrank ℝ E : ℝ) ^ 2 *
              (c3 ^ 2 * localSmoothness c δ α β z (rad z)) / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hℓ_rel (by positivity)) zero_le_two
        _ = (C ^ 2 * ((Module.finrank ℝ E : ℝ) * c3) ^ 2 *
              localSmoothness c δ α β z (rad z)) / (2 * L_p ^ 2 * (T : ℝ)) := by
            rw [hη_sq]; ring
        _ ≤ Δ / (2 * L_p ^ 2 * (T : ℝ)) := div_le_div_of_nonneg_right hC3_sq (by positivity)
        _ ≤ Δ / (2 * (T : ℝ)) :=
            div_le_div_of_nonneg_left hΔ_pos.le (by positivity) (by nlinarith [hLp2])
  rw [hnorm, hinner] at hdesc
  linarith

private theorem rsgf_high_prob_convergence_of_radius_tail
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ p : ℝ} {T : ℕ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT : 1 ≤ T)
    {rad : E → ℝ} (hrad_cont : Continuous rad) (hrad_nn : ∀ z, 0 ≤ rad z)
    (hbad_tail : 2 ≤ T → ∀ z : E,
      (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 |
          max (2 * δ) (rad z) <
            (stepFactorWithRadius c δ Δ α β rad z /
              (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ))) *
              ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} ≤
        p / (2 * (T : ℝ))) :
    let fδ := ballSmoothedFun δ f; let C_fun := stepFactorWithRadius c δ Δ α β rad
    let η_fun : E → ℝ := fun z ↦ C_fun z / (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ))
    let x := rsgfIter f δ η_fun x₀
    let C_path : SphereStreamSpace E → ℝ := fun ω ↦ (∑ k ∈ Finset.range T, C_fun (x k ω)) / T
    1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
      (∑ k ∈ Finset.range T, η_fun (x k ω) * ‖gradient fδ (x k ω)‖ ^ 2) /
        (∑ k ∈ Finset.range T, η_fun (x k ω)) ≤
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_path ω * Real.sqrt (T : ℝ))} := by
  dsimp only
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set μ := sphereStreamMeasure E
  set ℱ := sphereStreamFiltration E
  set fδ := NonsmoothOptimization.ballSmoothedFun δ f
  set L_p : ℝ := Real.log (2 * (T : ℝ) / p)
  set C_fun := stepFactorWithRadius c δ Δ α β rad
  set η_fun : E → ℝ := fun z ↦ C_fun z / (L_p * Real.sqrt (T : ℝ))
  set x := rsgfIter f δ η_fun x₀
  set C_path : SphereStreamSpace E → ℝ := fun ω ↦ (∑ k ∈ Finset.range T, C_fun (x k ω)) / T
  have hLp_half : 1 / 2 < L_p := half_lt_log_two_mul_div hp hT
  have hLp_pos : 0 < L_p := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hC_pos (z : E) : 0 < C_fun z :=
    stepFactorWithRadius_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ_pos hmod_pos hrad_nn z
  have hη_pos (z : E) : 0 < η_fun z := div_pos (hC_pos z) (mul_pos hLp_pos hsqrtT_pos)
  rcases eq_or_lt_of_le hT with rfl | hT_gt1
  · have hgood_univ : {ω : SphereStreamSpace E |
        (∀ k < 1, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        (∑ k ∈ Finset.range 1, η_fun (x k ω) * ‖gradient fδ (x k ω)‖ ^ 2) /
          (∑ k ∈ Finset.range 1, η_fun (x k ω)) ≤
          2 * Δ * L_p / (C_path ω * Real.sqrt (1 : ℕ))} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, Finset.sum_range_one, C_path, Nat.cast_one,
        div_one, Real.sqrt_one, mul_one, x, rsgfIter_zero]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk; rw [rsgfIter_zero]; linarith
      · rw [mul_div_cancel_left₀ _ (hη_pos x₀).ne', le_div_iff₀ (hC_pos x₀)]
        have hβ : β x₀ δ ≤ β x₀ (3 * δ) :=
          hf.monotoneOn_beta x₀ (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)
        have hg : ‖gradient fδ x₀‖ ≤ α x₀ + β x₀ (3 * δ) + 1 := by
          linarith [norm_gradient_ballSmoothedFun_le hf hδ x₀]
        have hC1 : C_fun x₀ ≤ Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) *
            (α x₀ + β x₀ (3 * δ) + 1) ^ 2) := by
          dsimp only [C_fun]; rw [stepFactorWithRadius_apply]; exact min_le_left _ _
        have hc3 : 0 < α x₀ + β x₀ (3 * δ) + 1 := by linarith [mod_three_pos hf hδ hmod_pos x₀]
        have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.one_le_cast.2 h1
        have hsq : ‖gradient fδ x₀‖ ^ 2 * C_fun x₀ ≤ Δ / 4 := by
          calc ‖gradient fδ x₀‖ ^ 2 * C_fun x₀
              ≤ (α x₀ + β x₀ (3 * δ) + 1) ^ 2 *
                  (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x₀ + β x₀ (3 * δ) + 1) ^ 2)) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg 2) hC1 (hC_pos x₀).le
                  (by positivity)
            _ = Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1)) := by field_simp [hc3.ne']
            _ ≤ Δ / 4 := div_le_div_of_nonneg_left hΔ_pos.le (by norm_num) (by linarith)
        nlinarith
    rw [hgood_univ, probReal_univ]; linarith [hp.1]
  have hT2 : 2 ≤ T := hT_gt1
  have hη_cont : Continuous η_fun :=
    (continuous_stepFactorWithRadius h1 hf (zero_lt_one.trans_le hc) hδ hmod_pos hrad_cont
      hrad_nn).div_const _
  have hgrad_cont : Continuous (gradient fδ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous_fderiv one_ne_zero)
  have hest_cont : Continuous (fun p : E × SphereRow E ↦
      NonsmoothOptimization.twoPointEstimator f δ p.1 (p.2 0 : E)) := by
    have hw_cont : Continuous (fun p : E × SphereRow E ↦ (p.2 0 : E)) :=
      continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
    have hf_cont := hf.locallyLipschitz.continuous
    have hfn : (fun p : E × SphereRow E ↦
        NonsmoothOptimization.twoPointEstimator f δ p.1 (p.2 0 : E)) = fun p ↦
        ((Module.finrank ℝ E : ℝ) / (2 * δ)) •
          ((f (p.1 + δ • (p.2 0 : E)) - f (p.1 - δ • (p.2 0 : E))) • (p.2 0 : E)) := by
      ext p; exact NonsmoothOptimization.twoPointEstimator_def f δ _ _
    rw [hfn]
    exact continuous_const.smul
      (((hf_cont.comp (continuous_fst.add (continuous_const.smul hw_cont))).sub
        (hf_cont.comp (continuous_fst.sub (continuous_const.smul hw_cont)))).smul hw_cont)
  let Φ : E × SphereRow E → ℝ := fun p ↦
    η_fun p.1 * ⟪gradient fδ p.1 - NonsmoothOptimization.twoPointEstimator f δ p.1 (p.2 0 : E),
      gradient fδ p.1⟫
  have hΦ_cont : Continuous Φ :=
    (hη_cont.comp continuous_fst).mul
      (((hgrad_cont.comp continuous_fst).sub hest_cont).inner (hgrad_cont.comp continuous_fst))
  let X : ℕ → SphereStreamSpace E → ℝ
    | 0 => fun _ ↦ 0
    | s + 1 => fun ω ↦ Φ (x s ω, ω s)
  set c_max : ℝ := Δ / (2 * L_p)
  set G : ℝ := Δ ^ 2 / (24 * L_p)
  have hX_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (X (k + 1)) := by
    have hxk : Measurable[ℱ (k + 1)] (x k) :=
      (measurable_rsgfIter hf.locallyLipschitz.continuous.measurable hη_cont.measurable x₀ k).mono
        (ℱ.mono (Nat.le_succ k)) le_rfl
    exact hΦ_cont.stronglyMeasurable.comp_measurable (hxk.prodMk (measurable_sphereStream_row k))
  have hX_bdd (k : ℕ) : ∀ᵐ ω ∂μ, |X (k + 1) ω| ≤ c_max :=
    Eventually.of_forall fun ω ↦
      (rsgf_martingale_step_bounds h1 hf hmod_pos hc hδ hΔ_pos hp hT2 hrad_nn (x k ω)).1 (ω k 0)
  have hX_int (k : ℕ) : Integrable (X (k + 1)) μ :=
    Integrable.of_bound ((hX_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable c_max <|
      (hX_bdd k).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω
  have hX_mds (k : ℕ) : μ[X (k + 1) | ℱ k] =ᵐ[μ] 0 := by
    have hxk := measurable_rsgfIter (δ := δ)
      hf.locallyLipschitz.continuous.measurable hη_cont.measurable x₀ k
    refine (condExp_indep_eq_integral (ℱ.le k) hxk (measurable_pi_apply k)
      (indep_sphereStreamFiltration_row h1 k) hΦ_cont.stronglyMeasurable (hX_int k)).trans
      (Eventually.of_forall fun ω ↦ ?_)
    rw [map_sphereStream_row h1 k]
    set z := x k ω
    have hψ_cont : Continuous (fun u : sphere (0 : E) 1 ↦
        η_fun z * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
          gradient fδ z⟫) :=
      continuous_const.mul ((continuous_const.sub
        (continuous_sphere_twoPoint hf.locallyLipschitz.continuous δ z)).inner continuous_const)
    have hmap := integral_map (μ := sphereRowMeasure E) (φ := fun r : SphereRow E ↦ r 0)
      (measurable_pi_apply 0).aemeasurable hψ_cont.aestronglyMeasurable
    rw [map_sphereRowMeasure_eval h1 0] at hmap
    change ∫ r : SphereRow E, η_fun z *
      ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (r 0 : E), gradient fδ z⟫
      ∂sphereRowMeasure E = 0
    rw [← hmap]
    exact (rsgf_martingale_step_bounds h1 hf hmod_pos hc hδ hΔ_pos hp hT2 hrad_nn z).2.1
  have hcond_sq (k : ℕ) :
      μ[fun ω' ↦ (X (k + 1) ω') ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ Δ ^ 2 / (24 * L_p * (T : ℝ)) := by
    have hxk := measurable_rsgfIter (δ := δ)
      hf.locallyLipschitz.continuous.measurable hη_cont.measurable x₀ k
    have hX2_int : Integrable (fun ω' ↦ (X (k + 1) ω') ^ 2) μ :=
      Integrable.of_bound (((hX_meas k).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable
        (c_max ^ 2) <| (hX_bdd k).mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have hΦ2_cont : Continuous (fun p : E × SphereRow E ↦ Φ p ^ 2) := hΦ_cont.pow 2
    refine (condExp_indep_eq_integral (ℱ.le k) hxk (measurable_pi_apply k)
      (indep_sphereStreamFiltration_row h1 k) hΦ2_cont.stronglyMeasurable hX2_int).mono
      fun ω hω ↦ ?_
    dsimp only at hω ⊢
    rw [hω, map_sphereStream_row h1 k]
    set z := x k ω
    have hψ₂_cont : Continuous (fun u : sphere (0 : E) 1 ↦
        (η_fun z * ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (u : E),
          gradient fδ z⟫) ^ 2) :=
      (continuous_const.mul ((continuous_const.sub
        (continuous_sphere_twoPoint hf.locallyLipschitz.continuous δ z)).inner
        continuous_const)).pow 2
    have hmap := integral_map (μ := sphereRowMeasure E) (φ := fun r : SphereRow E ↦ r 0)
      (measurable_pi_apply 0).aemeasurable hψ₂_cont.aestronglyMeasurable
    rw [map_sphereRowMeasure_eval h1 0] at hmap
    change ∫ r : SphereRow E, (η_fun z *
      ⟪gradient fδ z - NonsmoothOptimization.twoPointEstimator f δ z (r 0 : E), gradient fδ z⟫) ^ 2
      ∂sphereRowMeasure E ≤ _
    rw [← hmap]
    exact (rsgf_martingale_step_bounds h1 hf hmod_pos hc hδ hΔ_pos hp hT2 hrad_nn z).2.2
  have hpqv_ae : ∀ᵐ ω ∂μ,
      MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T,
        μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)] ω ≤ Δ ^ 2 / (24 * L_p * (T : ℝ)) := by
      have hfin : ∀ i ∈ (Finset.Icc 1 T : Set ℕ),
          ∀ᵐ ω ∂μ, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)] ω ≤ Δ ^ 2 / (24 * L_p * (T : ℝ)) := by
        intro i hi
        obtain ⟨hi1, _⟩ := Finset.mem_Icc.1 hi
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
        rw [Nat.add_sub_cancel]; exact hcond_sq k
      simpa using (ae_ball_iff (Finset.countable_toSet (Finset.Icc 1 T))).2 hfin
    filter_upwards [hall] with ω hω
    rw [predictableQuadVariation_martingalePartialSum_eq]
    calc ∑ i ∈ Finset.Icc 1 T, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)] ω
        ≤ ∑ _i ∈ Finset.Icc 1 T, (Δ ^ 2 / (24 * L_p * (T : ℝ))) := Finset.sum_le_sum hω
      _ = G := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          dsimp only [G]; field_simp [hT_pos.ne']
  set Bad : Set (SphereStreamSpace E) :=
    {ω | ∃ m ≤ T, Δ / 2 ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|}
  set N_pqv : Set (SphereStreamSpace E) :=
    {ω | ¬ MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G}
  have hN_null : μ N_pqv = 0 := by simpa [N_pqv, ae_iff] using hpqv_ae
  have hfreed := martingaleDiff_freedman_bound (μ := μ) (ℱ := ℱ) (X := X) (n := T)
    (c := c_max) (b := Δ / 2) (G := G) (fun k _ ↦ hX_meas k) (fun k _ ↦ hX_mds k)
    (by positivity) (fun k _ ↦ hX_bdd k) (by positivity) (by positivity)
  have hexp_eq : 2 * Real.exp (-(Δ / 2) ^ 2 / (2 * G + 2 * c_max * (Δ / 2) / 3)) =
      p / (T : ℝ) := by
    have hden : -(Δ / 2) ^ 2 / (2 * G + 2 * c_max * (Δ / 2) / 3) = -L_p := by
      dsimp only [G, c_max]; field_simp [hLp_pos.ne', hΔ_pos.ne']; ring
    rw [hden, Real.exp_neg, Real.exp_log (div_pos (mul_pos two_pos hT_pos) hp.1)]
    field_simp [hT_pos.ne', hp.1.ne']
  have hBad_le : μ.real Bad ≤ p / 2 := by
    have hsub : Bad ⊆
        {ω | (∃ m ≤ T, Δ / 2 ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
          MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G} ∪ N_pqv :=
      fun ω hω ↦ by
        by_cases hq : MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G
        · exact Or.inl ⟨hω, hq⟩
        · exact Or.inr hq
    calc μ.real Bad
        ≤ μ.real ({ω | (∃ m ≤ T, Δ / 2 ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
              MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G} ∪
            N_pqv) := measureReal_mono hsub
      _ ≤ μ.real {ω | (∃ m ≤ T, Δ / 2 ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
              MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G} +
            μ.real N_pqv := measureReal_union_le _ _
      _ = μ.real {ω | (∃ m ≤ T, Δ / 2 ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
              MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ T ω ≤ G} := by
          simp [Measure.real, hN_null]
      _ ≤ p / (T : ℝ) := hfreed.trans_eq hexp_eq
      _ ≤ p / 2 := div_le_div_of_nonneg_left hp.1.le zero_lt_two (Nat.ofNat_le_cast.2 hT2)
  set BadSet : Set (E × SphereRow E) :=
    {q | max (2 * δ) (rad q.1) <
      η_fun q.1 * ‖NonsmoothOptimization.twoPointEstimator f δ q.1 (q.2 0 : E)‖}
  have hBadSet_meas : MeasurableSet BadSet :=
    (isOpen_lt (continuous_const.max (hrad_cont.comp continuous_fst))
      ((hη_cont.comp continuous_fst).mul hest_cont.norm)).measurableSet
  set BadStep : ℕ → Set (SphereStreamSpace E) := fun k ↦
    {ω | max (2 * δ) (rad (x k ω)) <
      η_fun (x k ω) * ‖NonsmoothOptimization.twoPointEstimator f δ (x k ω) (ω k 0 : E)‖}
  have hBadStep_meas (k : ℕ) : MeasurableSet (BadStep k) := by
    have hxk := (measurable_rsgfIter (δ := δ)
      hf.locallyLipschitz.continuous.measurable hη_cont.measurable x₀ k).mono (ℱ.le k) le_rfl
    exact hBadSet_meas.preimage (hxk.prodMk (measurable_pi_apply k))
  have hBadStep_le (k : ℕ) : μ.real (BadStep k) ≤ p / (2 * (T : ℝ)) := by
    have hxk := measurable_rsgfIter (δ := δ)
      hf.locallyLipschitz.continuous.measurable hη_cont.measurable x₀ k
    have hind_int : Integrable ((BadStep k).indicator (1 : SphereStreamSpace E → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hBadStep_meas k)
    have hcond := condExp_indep_eq_integral (ℱ.le k) hxk (measurable_pi_apply k)
      (indep_sphereStreamFiltration_row h1 k) (stronglyMeasurable_const.indicator hBadSet_meas)
      hind_int
    have hcond_le : μ[(BadStep k).indicator (1 : SphereStreamSpace E → ℝ) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ p / (2 * (T : ℝ)) := by
      refine hcond.mono fun ω hω ↦ ?_
      change μ[fun ω' ↦ (BadSet.indicator (1 : E × SphereRow E → ℝ)) (x k ω', ω' k) | ℱ k] ω =
        ∫ r : SphereRow E, (BadSet.indicator (1 : E × SphereRow E → ℝ)) (x k ω, r)
          ∂(μ.map fun ω' ↦ ω' k) at hω
      have hstep_eq : (BadStep k).indicator (1 : SphereStreamSpace E → ℝ) =
          fun ω' ↦ (BadSet.indicator (1 : E × SphereRow E → ℝ)) (x k ω', ω' k) := rfl
      rw [hstep_eq, hω, map_sphereStream_row h1 k]
      set z := x k ω
      set S_z : Set (sphere (0 : E) 1) :=
        {u : sphere (0 : E) 1 |
          max (2 * δ) (rad z) < η_fun z * ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖}
      have hS_meas : MeasurableSet S_z :=
        (isOpen_lt continuous_const (continuous_const.mul
          (continuous_sphere_twoPoint hf.locallyLipschitz.continuous δ z).norm)).measurableSet
      have hmap := integral_map (μ := sphereRowMeasure E) (φ := fun r : SphereRow E ↦ r 0)
        (measurable_pi_apply 0).aemeasurable
        ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hS_meas).aestronglyMeasurable
      rw [map_sphereRowMeasure_eval h1 0] at hmap
      have hind_eq : (fun r : SphereRow E ↦
          (BadSet.indicator (1 : E × SphereRow E → ℝ)) (z, r)) =
          fun r : SphereRow E ↦ S_z.indicator (fun _ ↦ (1 : ℝ)) (r 0) := by
        ext r; simp only [Set.indicator_apply, Pi.one_apply, mem_ofPred_eq, BadSet, S_z]
      change ∫ r : SphereRow E, (BadSet.indicator (1 : E × SphereRow E → ℝ)) (z, r)
          ∂sphereRowMeasure E ≤ p / (2 * (T : ℝ))
      rw [hind_eq, ← hmap]
      change ∫ u : sphere (0 : E) 1, S_z.indicator (1 : sphere (0 : E) 1 → ℝ) u
          ∂uniformSphereMeasure E ≤ p / (2 * (T : ℝ))
      rw [integral_indicator_one hS_meas]
      exact hbad_tail hT2 z
    calc μ.real (BadStep k)
        = ∫ ω, (BadStep k).indicator (1 : SphereStreamSpace E → ℝ) ω ∂μ :=
          (integral_indicator_one (hBadStep_meas k)).symm
      _ = ∫ ω, μ[(BadStep k).indicator (1 : SphereStreamSpace E → ℝ) | ℱ k] ω ∂μ :=
          (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ _ω : SphereStreamSpace E, (p / (2 * (T : ℝ))) ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const _) hcond_le
      _ = p / (2 * (T : ℝ)) := by rw [integral_const, probReal_univ, one_smul]
  set AllBadSteps : Set (SphereStreamSpace E) := ⋃ k ∈ Finset.range T, BadStep k
  have hAllBadSteps_le : μ.real AllBadSteps ≤ p / 2 := by
    calc μ.real AllBadSteps
        ≤ ∑ k ∈ Finset.range T, μ.real (BadStep k) :=
          measureReal_biUnion_finset_le (Finset.range T) BadStep
      _ ≤ ∑ _k ∈ Finset.range T, (p / (2 * (T : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hBadStep_le k
      _ = p / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hT_pos.ne']
  set AllBad : Set (SphereStreamSpace E) := Bad ∪ AllBadSteps
  have hAllBad_le : μ.real AllBad ≤ p :=
    (measureReal_union_le Bad AllBadSteps).trans (by linarith [hBad_le, hAllBadSteps_le])
  have htele (m : ℕ) (hm : m ≤ T) (ω : SphereStreamSpace E) (hω_steps : ω ∉ AllBadSteps) :
      fδ (x m ω) - fδ x₀ + ∑ k ∈ Finset.range m, η_fun (x k ω) * ‖gradient fδ (x k ω)‖ ^ 2 ≤
        (∑ i ∈ Finset.Icc 1 m, X i ω) + (m : ℝ) * (Δ / (2 * (T : ℝ))) := by
    induction m with
    | zero => simp [x]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
        Nat.cast_succ]
      have hm_lt : m < T := hm
      have hm_not : ω ∉ BadStep m := fun hmem ↦
        hω_steps (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm_lt, hmem⟩)
      have hm_le : η_fun (x m ω) *
            ‖NonsmoothOptimization.twoPointEstimator f δ (x m ω) (ω m 0 : E)‖ ≤
          max (2 * δ) (rad (x m ω)) := not_lt.1 hm_not
      have hstep := rsgf_one_step_descent_bound h1 hf hmod_pos hc hδ hΔ_pos hp hT2 hrad_nn
        (x m ω) (ω m 0).2 hm_le
      have hstep' : fδ (x (m + 1) ω) - fδ (x m ω) + η_fun (x m ω) * ‖gradient fδ (x m ω)‖ ^ 2 ≤
          X (m + 1) ω + Δ / (2 * (T : ℝ)) := by
        dsimp only [x]; rw [rsgfIter_succ]; exact hstep
      linarith [ih (Nat.le_of_lt hm_lt)]
  set Good : Set (SphereStreamSpace E) := {ω |
    (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
    (∑ k ∈ Finset.range T, η_fun (x k ω) * ‖gradient fδ (x k ω)‖ ^ 2) /
      (∑ k ∈ Finset.range T, η_fun (x k ω)) ≤
      2 * Δ * L_p / (C_path ω * Real.sqrt (T : ℝ))}
  have hGood_sub : AllBadᶜ ⊆ Good := by
    intro ω hω
    rw [mem_compl_iff, mem_union, not_or] at hω
    obtain ⟨hω_bad, hω_steps⟩ := hω
    simp only [Bad, mem_ofPred_eq, not_exists, not_and, not_le] at hω_bad
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, η_fun (x j ω) * ‖gradient fδ (x j ω)‖ ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hη_pos _).le (sq_nonneg _)
      have hX_lt : ∑ i ∈ Finset.Icc 1 k, X i ω ≤ Δ / 2 := (le_abs_self _).trans (hω_bad k hk.le).le
      have hk_le : (k : ℝ) * (Δ / (2 * (T : ℝ))) ≤ Δ / 2 := by
        calc (k : ℝ) * (Δ / (2 * (T : ℝ)))
            ≤ (T : ℝ) * (Δ / (2 * (T : ℝ))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) (by positivity)
          _ = Δ / 2 := by field_simp [hT_pos.ne']
      linarith [htele k hk.le ω hω_steps]
    · have hX_lt : ∑ i ∈ Finset.Icc 1 T, X i ω ≤ Δ / 2 :=
        (le_abs_self _).trans (hω_bad T le_rfl).le
      have hB_eq : (T : ℝ) * (Δ / (2 * (T : ℝ))) = Δ / 2 := by field_simp [hT_pos.ne']
      have hgrad_sum : ∑ k ∈ Finset.range T, η_fun (x k ω) * ‖gradient fδ (x k ω)‖ ^ 2 ≤ 2 * Δ := by
        linarith [htele T le_rfl ω hω_steps, hf_low (x T ω)]
      have hC_path_pos : 0 < C_path ω := div_pos
        (Finset.sum_pos (fun k _ ↦ hC_pos (x k ω)) (Finset.nonempty_range_iff.2 (by omega))) hT_pos
      have hη_sum_eq : ∑ k ∈ Finset.range T, η_fun (x k ω) =
          C_path ω * Real.sqrt (T : ℝ) / L_p := by
        dsimp only [η_fun, C_path]; rw [← Finset.sum_div]
        field_simp [hT_pos.ne', hLp_pos.ne', hsqrtT_pos.ne']
        rw [Real.sq_sqrt hT_pos.le]
      rw [hη_sum_eq, div_le_iff₀ (by positivity : 0 < C_path ω * Real.sqrt (T : ℝ) / L_p)]
      have hrhs : 2 * Δ * L_p / (C_path ω * Real.sqrt (T : ℝ)) *
          (C_path ω * Real.sqrt (T : ℝ) / L_p) = 2 * Δ := by
        field_simp [hC_path_pos.ne', hsqrtT_pos.ne', hLp_pos.ne']
      exact hgrad_sum.trans_eq hrhs.symm
  have huniv : (1 : ℝ) ≤ μ.real AllBadᶜ + μ.real AllBad :=
    probReal_univ.symm.trans_le <| (compl_union_self AllBad) ▸ measureReal_union_le AllBadᶜ AllBad
  have hmono : μ.real AllBadᶜ ≤ μ.real Good := measureReal_mono hGood_sub
  linarith

/-- **Main Theorem 1 (`thm:result_sgd`, Appendix D.3)**: Under `(α, β)`-subgradient growth,
positive local modulus `α(x) + β(x, δ) > 0`, lower bound `f_star ≤ ballSmoothedFun δ f`, and
initial gap `ballSmoothedFun δ f x₀ - f_star ≤ Δ`, Algorithm 1 (`rsgfIter` with `rsgfStepSize`)
keeps all `T` iterates in the `2 Δ`-sublevel set and achieves the path-averaged squared gradient
bound with probability at least `1 - p`. -/
theorem rsgf_high_prob_convergence
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ p : ℝ} {T : ℕ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT : 1 ≤ T) :
    let fδ := ballSmoothedFun δ f; let x := rsgfIter f δ (rsgfStepSize c δ Δ p T α β) x₀
    let η_step := fun k ω ↦ rsgfStepSize c δ Δ p T α β (x k ω)
    let C_path := fun ω ↦ (∑ k ∈ Finset.range T, rsgfStepFactor c δ Δ T α β (x k ω)) / T
    1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
      (∑ k ∈ Finset.range T, η_step k ω * ‖gradient fδ (x k ω)‖ ^ 2) /
        (∑ k ∈ Finset.range T, η_step k ω) ≤
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_path ω * Real.sqrt (T : ℝ))} := by
  have hc3_cont : Continuous (fun z : E ↦ α z + β z (3 * δ)) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ by positivity)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hrad_cont : Continuous (fun z : E ↦ Δ / ((α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) :=
    continuous_const.div ((hc3_cont.add continuous_const).mul continuous_const) fun z ↦ by
      have := mod_three_pos hf hδ hmod_pos z; positivity
  have hrad_nn (z : E) : 0 ≤ Δ / ((α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ)) := by
    have := mod_three_pos hf hδ hmod_pos z; positivity
  dsimp only
  rw [rsgfStepSize_def, rsgfStepFactor_def]
  refine rsgf_high_prob_convergence_of_radius_tail h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hp hT
    hrad_cont hrad_nn fun hT2 z ↦ ?_
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set c3 := α z + β z (3 * δ)
  set L_p := Real.log (2 * (T : ℝ) / p)
  have hc3_pos : 0 < c3 := mod_three_pos hf hδ hmod_pos z
  have hLp_gt1 : 1 < L_p := by linarith [nine_eighths_lt_log_two_mul_div hp hT2]
  have hC1 : stepFactorWithRadius c δ Δ α β
      (fun u ↦ Δ / ((α u + β u (3 * δ) + 1) * Real.sqrt (T : ℝ))) z ≤
      Δ / (2 * (d + 1) * (c3 + 1) ^ 2) := by
    rw [stepFactorWithRadius_apply]; exact min_le_left _ _
  have hratio : d ≤ 2 * (d + 1) * L_p := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h1
    nlinarith
  have hempty :
      {u : sphere (0 : E) 1 |
        max (2 * δ) (Δ / ((α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) <
          (stepFactorWithRadius c δ Δ α β
            (fun u ↦ Δ / ((α u + β u (3 * δ) + 1) * Real.sqrt (T : ℝ))) z /
            (L_p * Real.sqrt (T : ℝ))) *
            ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
    rw [mem_ofPred_eq] at hu
    refine not_le_of_gt hu ?_
    have hg : ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ≤ d * (c3 + 1) :=
      (norm_twoPointEstimator_le_three_delta hf hδ z u.2).trans (by nlinarith)
    have hle :
        (stepFactorWithRadius c δ Δ α β
            (fun u ↦ Δ / ((α u + β u (3 * δ) + 1) * Real.sqrt (T : ℝ))) z /
            (L_p * Real.sqrt (T : ℝ))) *
          ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ≤
          Δ / ((c3 + 1) * Real.sqrt (T : ℝ)) := by
      calc _ ≤ ((Δ / (2 * (d + 1) * (c3 + 1) ^ 2)) / (L_p * Real.sqrt (T : ℝ))) *
              (d * (c3 + 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right hC1 (by positivity)) hg (norm_nonneg _)
              (by positivity)
        _ = (d / (2 * (d + 1) * L_p)) * (Δ / ((c3 + 1) * Real.sqrt (T : ℝ))) := by
            field_simp [(by positivity : (0 : ℝ) < c3 + 1).ne', hLp_gt1.ne', hsqrtT_pos.ne']
        _ ≤ 1 * (Δ / ((c3 + 1) * Real.sqrt (T : ℝ))) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 hratio) (by positivity)
        _ = Δ / ((c3 + 1) * Real.sqrt (T : ℝ)) := one_mul _
    exact hle.trans (le_max_right _ _)
  rw [hempty, measureReal_empty]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  exact div_nonneg hp.1.le (by positivity)

private lemma rsgf_literal_tail_le (h4 : 4 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ p : ℝ} {T : ℕ} (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ)
    (hΔ_pos : 0 < Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT2 : 2 ≤ T) (z : E) :
    (uniformSphereMeasure E).real
      {u : sphere (0 : E) 1 |
        max (2 * δ) (Δ / ((Module.finrank ℝ E : ℝ) * (α z + β z (3 * δ) + 1) *
          Real.sqrt (T : ℝ))) <
          (stepFactorWithRadius c δ Δ α β
            (fun u ↦ Δ / ((Module.finrank ℝ E : ℝ) * (α u + β u (3 * δ) + 1) *
              Real.sqrt (T : ℝ))) z /
            (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ))) *
            ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} ≤
      p / (2 * (T : ℝ)) := by
  have h1 : 1 ≤ Module.finrank ℝ E := by omega
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set L_p : ℝ := Real.log (2 * (T : ℝ) / p)
  set rad_lit : E → ℝ := fun u ↦ Δ / (d * (α u + β u (3 * δ) + 1) * Real.sqrt (T : ℝ))
  set C_lit : ℝ := stepFactorWithRadius c δ Δ α β rad_lit z
  set η_lit : ℝ := C_lit / (L_p * Real.sqrt (T : ℝ))
  set c1 : ℝ := α z + β z δ
  set c3 : ℝ := α z + β z (3 * δ)
  have hd4 : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.2 h4
  have hd_pos : 0 < d := by linarith
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.2 hT2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hsqrt_d_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  have hc1_pos : 0 < c1 := hmod_pos z
  have hc3_pos : 0 < c3 := mod_three_pos hf hδ hmod_pos z
  have hc1_le_c3 : c1 ≤ c3 := add_le_add_right
    (hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)) _
  have hlog4_lt : Real.log 4 < L_p := by
    have h4_lt : (4 : ℝ) < 2 * (T : ℝ) / p := by rw [lt_div_iff₀ hp.1]; nlinarith [hp.2]
    exact Real.log_lt_log (by norm_num) h4_lt
  have hlog4_gt : 2 * (0.6931471803 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  have hLp_pos : 0 < L_p := by linarith
  have hrad_nn (u : E) : 0 ≤ rad_lit u := by
    have := mod_three_pos hf hδ hmod_pos u; positivity
  have hC_pos : 0 < C_lit :=
    stepFactorWithRadius_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ_pos hmod_pos hrad_nn z
  have hη_pos : 0 < η_lit := div_pos hC_pos (mul_pos hLp_pos hsqrtT_pos)
  set A_θ : ℝ := 4 * (d + 1) * Real.sqrt d * L_p ^ 3 * Real.sqrt (T : ℝ)
  have hA_pos : 0 < A_θ := by positivity
  set θ : ℝ := A_θ ^ (1 / 3 : ℝ) * c1
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ3 : θ ^ 3 = A_θ * c1 ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (A_θ ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hA_pos.le,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hηθ_le : η_lit * θ ≤ max (2 * δ) (rad_lit z) := by
    have hC1 : C_lit ≤ Δ / (2 * (d + 1) * (c3 + 1) ^ 2) := by
      dsimp only [C_lit]; rw [stepFactorWithRadius_apply]; exact min_le_left _ _
    have hC3 : C_lit ≤ 1 / (d * c3) * Real.sqrt (Δ / localSmoothness c δ α β z (rad_lit z)) := by
      dsimp only [C_lit]; rw [stepFactorWithRadius_apply]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hℓ_pos := localSmoothness_pos h1 hf (zero_lt_one.trans_le hc) hδ (hrad_nn z) hmod_pos z
    have hℓ_ge : Real.sqrt d * c1 / δ ≤ localSmoothness c δ α β z (rad_lit z) := by
      rw [localSmoothness_def]
      have hβ_rad : β z δ ≤ β z (rad_lit z + δ) :=
        hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (add_nonneg (hrad_nn z) hδ.le))
          (by linarith [hrad_nn z])
      have hsum : 2 * c1 ≤ 2 * α z + β z δ + β z (rad_lit z + δ) := by
        dsimp only [c1]; linarith
      calc Real.sqrt d * c1 / δ
          = 1 * Real.sqrt d * (2 * c1) / (2 * δ) := by ring
        _ ≤ c * Real.sqrt d * (2 * α z + β z δ + β z (rad_lit z + δ)) / (2 * δ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right hc hsqrt_d_pos.le) hsum (by positivity)
                (by positivity))
              (by positivity)
    have hC3_sq : C_lit ^ 2 ≤ (Δ * δ / (Real.sqrt d * c1)) / (d ^ 2 * c3 ^ 2) := by
      have hsq := pow_le_pow_left₀ hC_pos.le hC3 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (div_nonneg hΔ_pos.le hℓ_pos.le)] at hsq
      have hdiv : Δ / localSmoothness c δ α β z (rad_lit z) ≤ Δ * δ / (Real.sqrt d * c1) := by
        refine (div_le_div_of_nonneg_left hΔ_pos.le (by positivity) hℓ_ge).trans_eq ?_
        field_simp [hsqrt_d_pos.ne', hc1_pos.ne', hδ.ne']
      exact hsq.trans <| (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)
    have hsqrtT3 : Real.sqrt (T : ℝ) ^ 3 = (T : ℝ) * Real.sqrt (T : ℝ) := by
      rw [pow_succ', Real.sq_sqrt hT_pos.le, mul_comm]
    have hcube_le : (η_lit * θ) ^ 3 ≤ max (2 * δ) (rad_lit z) ^ 3 := by
      have hprod_le : (C_lit * C_lit ^ 2) * (A_θ * c1 ^ 3) / (L_p ^ 3 * Real.sqrt (T : ℝ) ^ 3) ≤
          (2 * δ) * rad_lit z ^ 2 * (c1 / c3) ^ 2 := by
        have hC_cube := mul_le_mul hC1 hC3_sq (sq_nonneg C_lit) (by positivity)
        have hnum := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_cube (by positivity : 0 ≤ A_θ * c1 ^ 3))
          (by positivity : 0 ≤ L_p ^ 3 * Real.sqrt (T : ℝ) ^ 3)
        refine hnum.trans_eq ?_
        rw [hsqrtT3]
        dsimp only [A_θ, rad_lit]
        change _ = (2 * δ) * (Δ / (d * (c3 + 1) * Real.sqrt (T : ℝ))) ^ 2 * (c1 / c3) ^ 2
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]
        field_simp [hd_pos.ne', hsqrt_d_pos.ne', hc1_pos.ne', hc3_pos.ne', hLp_pos.ne',
          hT_pos.ne', hsqrtT_pos.ne', (by positivity : (0 : ℝ) < c3 + 1).ne']
        ring
      have hc13_sq : (c1 / c3) ^ 2 ≤ 1 := by
        simpa [one_pow] using pow_le_pow_left₀ (by positivity) ((div_le_one hc3_pos).2 hc1_le_c3) 2
      have hmax_cube : (2 * δ) * rad_lit z ^ 2 ≤ max (2 * δ) (rad_lit z) ^ 3 := by
        have hm1 : 2 * δ ≤ max (2 * δ) (rad_lit z) := le_max_left _ _
        have hm2 : rad_lit z ^ 2 ≤ max (2 * δ) (rad_lit z) ^ 2 :=
          pow_le_pow_left₀ (hrad_nn z) (le_max_right _ _) 2
        exact (mul_le_mul hm1 hm2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
      calc (η_lit * θ) ^ 3
          = (C_lit * C_lit ^ 2) * (A_θ * c1 ^ 3) / (L_p ^ 3 * Real.sqrt (T : ℝ) ^ 3) := by
            dsimp only [η_lit]; rw [mul_pow, div_pow, mul_pow, hθ3]; ring
        _ ≤ (2 * δ) * rad_lit z ^ 2 * (c1 / c3) ^ 2 := hprod_le
        _ ≤ (2 * δ) * rad_lit z ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hc13_sq (by positivity)
        _ ≤ max (2 * δ) (rad_lit z) ^ 3 := by linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube_le
  have hsub :
      {u : sphere (0 : E) 1 |
        max (2 * δ) (rad_lit z) <
          η_lit * ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} ⊆
      {u : sphere (0 : E) 1 |
        θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} := by
    intro u hu
    rw [mem_ofPred_eq] at hu ⊢
    exact (lt_of_mul_lt_mul_left (hηθ_le.trans_lt hu) hη_pos.le).le
  have hmono : (uniformSphereMeasure E).real
      {u : sphere (0 : E) 1 |
        max (2 * δ) (rad_lit z) <
          η_lit * ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} ≤
      (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 |
          θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} :=
    measureReal_mono hsub
  have hexp_eq : Real.exp (-L_p) = p / (2 * (T : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos two_pos hT_pos) hp.1)]
    field_simp [hT_pos.ne', hp.1.ne']
  rw [← hexp_eq]
  rcases le_or_gt (Module.finrank ℝ E) 15 with hd15 | hd16
  · refine hmono.trans ((measureReal_twoPointEstimator_norm_ge_le_sqrt_dim h4 hd15 hf hδ z
      hθ_nn).trans ?_)
    rw [show (5 : ℝ) * Real.exp (-θ ^ 2 / (2 * d * c1 ^ 2)) =
        Real.exp (Real.log 5 + (-θ ^ 2 / (2 * d * c1 ^ 2))) by
      rw [Real.exp_add, Real.exp_log (by norm_num)], Real.exp_le_exp]
    suffices hsuff : L_p + Real.log 5 ≤ θ ^ 2 / (2 * d * c1 ^ 2) by
      rw [neg_div]; linarith
    have hlog5 : Real.log 5 < (7 / 6 : ℝ) * L_p := by
      have h56 : (5 : ℝ) ^ 6 < (4 : ℝ) ^ 7 := by norm_num
      have hlog := Real.log_lt_log (by norm_num) h56
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hnum_lt : (13 / 6 : ℝ) ^ 3 < 4 * L_p ^ 3 := by
      have h1 : (13 / 6 : ℝ) ^ 3 < 4 * (2 * (0.6931471803 : ℝ)) ^ 3 := by norm_num
      have h2 : (2 * (0.6931471803 : ℝ)) ^ 3 < L_p ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      linarith
    have hcube_lhs : (L_p + Real.log 5) ^ 3 ≤ 4 * L_p ^ 6 := by
      have h1 : (L_p + Real.log 5) ^ 3 ≤ ((13 / 6 : ℝ) * L_p) ^ 3 :=
        pow_le_pow_left₀ (add_nonneg hLp_pos.le (Real.log_nonneg (by norm_num)))
          (by linarith) 3
      calc (L_p + Real.log 5) ^ 3
          ≤ (13 / 6 : ℝ) ^ 3 * L_p ^ 3 := h1.trans_eq (by ring)
        _ ≤ (4 * L_p ^ 3) * L_p ^ 3 := mul_le_mul_of_nonneg_right hnum_lt.le (by positivity)
        _ = 4 * L_p ^ 6 := by ring
    have hcube_rhs : 4 * L_p ^ 6 ≤ (θ ^ 2 / (2 * d * c1 ^ 2)) ^ 3 := by
      have hrhs_eq : (θ ^ 2 / (2 * d * c1 ^ 2)) ^ 3 =
          2 * ((d + 1) ^ 2 / d ^ 2) * (T : ℝ) * L_p ^ 6 := by
        have hθ6 : (θ ^ 2) ^ 3 = A_θ ^ 2 * c1 ^ 6 := by
          calc (θ ^ 2) ^ 3 = (θ ^ 3) ^ 2 := by ring
            _ = (A_θ * c1 ^ 3) ^ 2 := by rw [hθ3]
            _ = A_θ ^ 2 * c1 ^ 6 := by ring
        calc (θ ^ 2 / (2 * d * c1 ^ 2)) ^ 3
            = (θ ^ 2) ^ 3 / (2 * d * c1 ^ 2) ^ 3 := div_pow _ _ 3
          _ = A_θ ^ 2 * c1 ^ 6 / (2 * d * c1 ^ 2) ^ 3 := by rw [hθ6]
          _ = 2 * ((d + 1) ^ 2 / d ^ 2) * (T : ℝ) * L_p ^ 6 := by
              rw [show A_θ ^ 2 = 16 * (d + 1) ^ 2 * d * L_p ^ 6 * (T : ℝ) by
                dsimp only [A_θ]; rw [mul_pow, mul_pow, mul_pow, mul_pow,
                  Real.sq_sqrt hd_pos.le, Real.sq_sqrt hT_pos.le]; ring]
              field_simp [hd_pos.ne', hc1_pos.ne']; ring
      rw [hrhs_eq]
      have hd_ratio : (1 : ℝ) ≤ (d + 1) ^ 2 / d ^ 2 :=
        (one_le_div (sq_pos_of_pos hd_pos)).2 (pow_le_pow_left₀ hd_pos.le (by linarith) 2)
      calc 4 * L_p ^ 6 = 2 * 1 * 2 * L_p ^ 6 := by ring
        _ ≤ 2 * ((d + 1) ^ 2 / d ^ 2) * (T : ℝ) * L_p ^ 6 := by gcongr
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hcube_lhs.trans hcube_rhs)
  · have hd16_real : (16 : ℝ) ≤ d := Nat.ofNat_le_cast.2 (by omega)
    have hd2_pos : 0 < d - 2 := by linarith
    refine hmono.trans ((measureReal_twoPointEstimator_norm_ge_le_sharp
      (by omega : 3 ≤ Module.finrank ℝ E) hf hδ z hθ_nn).trans ?_)
    rw [show (4 : ℝ) * Real.exp (-(d - 2) * θ ^ 2 / (2 * d ^ 2 * c1 ^ 2)) =
        Real.exp (Real.log 4 + (-(d - 2) * θ ^ 2 / (2 * d ^ 2 * c1 ^ 2))) by
      rw [Real.exp_add, Real.exp_log (by norm_num)], Real.exp_le_exp]
    suffices hsuff : L_p + Real.log 4 ≤ (d - 2) * θ ^ 2 / (2 * d ^ 2 * c1 ^ 2) by
      rw [neg_mul, neg_div]; linarith
    have hcube_lhs : (L_p + Real.log 4) ^ 3 ≤ 8 * L_p ^ 3 := by
      have h1 : (L_p + Real.log 4) ^ 3 ≤ (2 * L_p) ^ 3 :=
        pow_le_pow_left₀ (add_nonneg hLp_pos.le (Real.log_nonneg (by norm_num)))
          (by linarith) 3
      exact h1.trans_eq (by ring)
    set m : ℝ := d - 16
    have hm_nn : 0 ≤ m := sub_nonneg.2 hd16_real
    have hpoly : 14 ^ 3 * 17 ^ 2 * d ^ 5 ≤ 16 ^ 5 * (d - 2) ^ 3 * (d + 1) ^ 2 := by
      rw [show d = m + 16 by dsimp only [m]; ring,
        show m + 16 - 2 = m + 14 by ring, show m + 16 + 1 = m + 17 by ring, ← sub_nonneg]
      have hid : 16 ^ 5 * (m + 14) ^ 3 * (m + 17) ^ 2 - 14 ^ 3 * 17 ^ 2 * (m + 16) ^ 5 =
          255560 * m ^ 5 + 16250496 * m ^ 4 + 386846720 * m ^ 3 +
            4086104064 * m ^ 2 + 16159080448 * m := by ring
      rw [hid]; positivity
    have hnum_lt : 2 * (16 : ℝ) ^ 5 / (14 ^ 3 * 17 ^ 2) < L_p ^ 3 := by
      have h1 : 2 * (16 : ℝ) ^ 5 / (14 ^ 3 * 17 ^ 2) < (2 * (0.6931471803 : ℝ)) ^ 3 := by norm_num
      have h2 : (2 * (0.6931471803 : ℝ)) ^ 3 < L_p ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      linarith
    have hratio_le : 2 * d ^ 5 ≤ L_p ^ 3 * ((d - 2) ^ 3 * (d + 1) ^ 2) := by
      have h1 : 2 * d ^ 5 / ((d - 2) ^ 3 * (d + 1) ^ 2) ≤
          2 * (16 : ℝ) ^ 5 / (14 ^ 3 * 17 ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact (div_le_iff₀ (by positivity : 0 < (d - 2) ^ 3 * (d + 1) ^ 2)).1
        (h1.trans hnum_lt.le)
    have hcube_rhs : 8 * L_p ^ 3 ≤ ((d - 2) * θ ^ 2 / (2 * d ^ 2 * c1 ^ 2)) ^ 3 := by
      have hrhs_eq : ((d - 2) * θ ^ 2 / (2 * d ^ 2 * c1 ^ 2)) ^ 3 =
          (2 * (d - 2) ^ 3 * (d + 1) ^ 2 / d ^ 5) * (T : ℝ) * L_p ^ 6 := by
        have hθ6 : (θ ^ 2) ^ 3 = A_θ ^ 2 * c1 ^ 6 := by
          calc (θ ^ 2) ^ 3 = (θ ^ 3) ^ 2 := by ring
            _ = (A_θ * c1 ^ 3) ^ 2 := by rw [hθ3]
            _ = A_θ ^ 2 * c1 ^ 6 := by ring
        calc ((d - 2) * θ ^ 2 / (2 * d ^ 2 * c1 ^ 2)) ^ 3
            = (d - 2) ^ 3 * (θ ^ 2) ^ 3 / (2 * d ^ 2 * c1 ^ 2) ^ 3 := by
              rw [div_pow, mul_pow (d - 2) (θ ^ 2) 3]
          _ = (d - 2) ^ 3 * (A_θ ^ 2 * c1 ^ 6) / (2 * d ^ 2 * c1 ^ 2) ^ 3 := by rw [hθ6]
          _ = (2 * (d - 2) ^ 3 * (d + 1) ^ 2 / d ^ 5) * (T : ℝ) * L_p ^ 6 := by
              rw [show A_θ ^ 2 = 16 * (d + 1) ^ 2 * d * L_p ^ 6 * (T : ℝ) by
                dsimp only [A_θ]; rw [mul_pow, mul_pow, mul_pow, mul_pow,
                  Real.sq_sqrt hd_pos.le, Real.sq_sqrt hT_pos.le]; ring]
              field_simp [hd_pos.ne', hc1_pos.ne']; ring
      rw [hrhs_eq]
      have h8_le : 8 * L_p ^ 3 ≤ (4 * (d - 2) ^ 3 * (d + 1) ^ 2 / d ^ 5) * L_p ^ 6 := by
        rw [← sub_nonneg]
        have hid : (4 * (d - 2) ^ 3 * (d + 1) ^ 2 / d ^ 5) * L_p ^ 6 - 8 * L_p ^ 3 =
            4 * L_p ^ 3 / d ^ 5 * (L_p ^ 3 * ((d - 2) ^ 3 * (d + 1) ^ 2) - 2 * d ^ 5) := by
          field_simp [hd_pos.ne']; ring
        rw [hid]
        exact mul_nonneg (by positivity) (sub_nonneg.2 hratio_le)
      calc 8 * L_p ^ 3
          ≤ (2 * (d - 2) ^ 3 * (d + 1) ^ 2 / d ^ 5) * 2 * L_p ^ 6 := h8_le.trans_eq (by ring)
        _ ≤ (2 * (d - 2) ^ 3 * (d + 1) ^ 2 / d ^ 5) * (T : ℝ) * L_p ^ 6 := by gcongr
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hcube_lhs.trans hcube_rhs)

/-- **Literal-Radius High-Probability Convergence Theorem (`thm:result_sgd`)**: For **all**
dimensions `1 ≤ finrank ℝ E`, the literal displayed step-size schedule `rsgfStepSizeLiteral`
(with the extra dimension factor `d` in the smoothness radius) keeps all `T` iterates in the
`2 Δ`-sublevel set and achieves the path-averaged squared gradient bound with probability at least
`1 - p`. -/
theorem rsgf_high_prob_convergence_literal
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ p : ℝ} {T : ℕ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT : 1 ≤ T) :
    let fδ := ballSmoothedFun δ f; let x := rsgfIter f δ (rsgfStepSizeLiteral c δ Δ p T α β) x₀
    let η_step := fun k ω ↦ rsgfStepSizeLiteral c δ Δ p T α β (x k ω)
    let C_path := fun ω ↦ (∑ k ∈ Finset.range T, rsgfStepFactorLiteral c δ Δ T α β (x k ω)) / T
    1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
      (∑ k ∈ Finset.range T, η_step k ω * ‖gradient fδ (x k ω)‖ ^ 2) /
        (∑ k ∈ Finset.range T, η_step k ω) ≤
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_path ω * Real.sqrt (T : ℝ))} := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hc3_cont : Continuous (fun z : E ↦ α z + β z (3 * δ)) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ by positivity)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hrad_cont : Continuous (fun z : E ↦
      Δ / ((Module.finrank ℝ E : ℝ) * (α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) :=
    continuous_const.div
      ((continuous_const.mul (hc3_cont.add continuous_const)).mul continuous_const)
      fun z ↦ by have := mod_three_pos hf hδ hmod_pos z; positivity
  have hrad_nn (z : E) :
      0 ≤ Δ / ((Module.finrank ℝ E : ℝ) * (α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ)) := by
    have := mod_three_pos hf hδ hmod_pos z; positivity
  dsimp only
  rw [rsgfStepSizeLiteral_def, rsgfStepFactorLiteral_def]
  refine rsgf_high_prob_convergence_of_radius_tail h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hp hT
    hrad_cont hrad_nn fun hT2 z ↦ ?_
  rcases le_or_gt (Module.finrank ℝ E) 3 with h3 | h4
  · set d : ℝ := (Module.finrank ℝ E : ℝ)
    set c3 := α z + β z (3 * δ)
    set L_p := Real.log (2 * (T : ℝ) / p)
    have hc3_pos : 0 < c3 := mod_three_pos hf hδ hmod_pos z
    have hLp_gt : 9 / 8 < L_p := nine_eighths_lt_log_two_mul_div hp hT2
    have hd_le3 : d ≤ 3 := Nat.cast_le.2 h3
    have hd_ge1 : 1 ≤ d := Nat.one_le_cast.2 h1
    have hC1 : stepFactorWithRadius c δ Δ α β
        (fun u ↦ Δ / (d * (α u + β u (3 * δ) + 1) * Real.sqrt (T : ℝ))) z ≤
        Δ / (2 * (d + 1) * (c3 + 1) ^ 2) := by
      rw [stepFactorWithRadius_apply]; exact min_le_left _ _
    have hratio : d ^ 2 ≤ 2 * (d + 1) * L_p := by nlinarith
    have hempty :
        {u : sphere (0 : E) 1 |
          max (2 * δ) (Δ / (d * (α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) <
            (stepFactorWithRadius c δ Δ α β
              (fun u ↦ Δ / (d * (α u + β u (3 * δ) + 1) * Real.sqrt (T : ℝ))) z /
              (L_p * Real.sqrt (T : ℝ))) *
              ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
      rw [mem_ofPred_eq] at hu
      refine not_le_of_gt hu ?_
      have hg : ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ≤ d * (c3 + 1) :=
        (norm_twoPointEstimator_le_three_delta hf hδ z u.2).trans (by nlinarith)
      have hle :
          (stepFactorWithRadius c δ Δ α β
              (fun u ↦ Δ / (d * (α u + β u (3 * δ) + 1) * Real.sqrt (T : ℝ))) z /
              (L_p * Real.sqrt (T : ℝ))) *
            ‖NonsmoothOptimization.twoPointEstimator f δ z (u : E)‖ ≤
            Δ / (d * (c3 + 1) * Real.sqrt (T : ℝ)) := by
        calc _ ≤ ((Δ / (2 * (d + 1) * (c3 + 1) ^ 2)) / (L_p * Real.sqrt (T : ℝ))) *
                (d * (c3 + 1)) :=
              mul_le_mul (div_le_div_of_nonneg_right hC1 (by positivity)) hg (norm_nonneg _)
                (by positivity)
          _ = (d ^ 2 / (2 * (d + 1) * L_p)) * (Δ / (d * (c3 + 1) * Real.sqrt (T : ℝ))) := by
              field_simp [hd_pos.ne', (by positivity : (0 : ℝ) < c3 + 1).ne',
                (by linarith : (0 : ℝ) < L_p).ne', hsqrtT_pos.ne']
          _ ≤ 1 * (Δ / (d * (c3 + 1) * Real.sqrt (T : ℝ))) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 hratio) (by positivity)
          _ = Δ / (d * (c3 + 1) * Real.sqrt (T : ℝ)) := one_mul _
      exact hle.trans (le_max_right _ _)
    rw [hempty, measureReal_empty]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    exact div_nonneg hp.1.le (by positivity)
  · exact rsgf_literal_tail_le (by omega : 4 ≤ Module.finrank ℝ E) hf hmod_pos hc hδ hΔ_pos hp
      hT2 z

end ConvergenceProof

end Papers.arxiv_2508_13496

end
