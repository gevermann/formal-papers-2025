module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Jorge Cortes, "Set-valued
   regression and cautious suboptimization: From noisy data to optimality", arXiv:2506.07622,
   https://arxiv.org/abs/2506.07622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07622.TrajectoryConcentration

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.ConditionalProbability

/-!
# Expected Uncertainty Convergence and Stochastic Optimality Gap

This module completes Section IV and Section V of Jaap Eising and Jorge Cortés, *Set-valued
regression and cautious suboptimization: From noisy data to optimality* (`arXiv:2506.07622v1`),
under standard Lean axioms:

1. **Pathwise monotonicity and ball bounds for uncertainty**: nested parameter intersections yield
   deterministic and almost-sure monotonicity of `uncertainty`, while ball containment of
   `shiftedParamSet γHat Γ` bounds `uncertainty φ Γ y` by `2 * r * ‖WithLp.toLp 2 (basisVec φ y)‖`.
2. **Expected uncertainty convergence (Theorem IV.3)**: under independent uniform disturbances on
   `quadSet P_mat` and smallest singular value excitation, `uncertainty` is integrable at every
   step, decreases almost surely and in expectation, and converges almost surely and in expectation
   to `0` (`uncertainty_under_repeated_measurements`).
3. **Expected optimality-gap convergence**: combining the compact-set stopping criterion
   (`stopping_criterion_of_isCompact`) with uniform uncertainty decay shows that both
   `∫ ω, sSup (uncertainty φ Γ_m '' S) ∂P` and the expected cautious optimality gap
   `∫ ω, (sInf (phiUpper φ Γ_m '' S) - sInf (paramFun φ γHat '' S)) ∂P` converge to `0` on any
   nonempty compact set `S`.
4. **Canonical i.i.d. product probability space and Section V stochastic benchmarks**: constructs
   the canonical infinite product law `uniformNoiseMeasure` and disturbance process
   `uniformNoiseProcess`, instantiates a joint non-vacuity witness for
   `uncertainty_under_repeated_measurements` on `(crossQuadBasis, crossStencil)`, and proves full
   stochastic parameter, uncertainty, and optimality-gap convergence on the Section V simulation
   benchmark `(simBasis, simStencil, simNoiseMatrix, simTrueParam, simInitialNoise, simInitPoint)`.

## Main declarations

- `Papers.arxiv_2506_07622.uncertainty_le_of_shiftedParamSet_subset_closedBall`,
  `Papers.arxiv_2506_07622.antitone_uncertainty_cumConsistentParams`,
  `Papers.arxiv_2506_07622.ae_uncertainty_cumConsistentParams_succ_le`.
- `Papers.arxiv_2506_07622.integrable_uncertainty_cumConsistentParams`,
  `Papers.arxiv_2506_07622.antitone_integral_uncertainty_cumConsistentParams`,
  `Papers.arxiv_2506_07622.ae_tendsto_uncertainty_cumConsistentParams_zero`,
  `Papers.arxiv_2506_07622.tendsto_integral_uncertainty_cumConsistentParams_zero`,
  `Papers.arxiv_2506_07622.uncertainty_under_repeated_measurements`.
- `Papers.arxiv_2506_07622.tendsto_integral_sSup_uncertainty_zero`,
  `Papers.arxiv_2506_07622.tendsto_integral_optimalityGap_zero`,
  `Papers.arxiv_2506_07622.tendsto_integral_optimalityGap_zero_along_trajectory`.
- `Papers.arxiv_2506_07622.uniformNoiseMeasure`,
  `Papers.arxiv_2506_07622.uniformNoiseProcess`,
  `Papers.arxiv_2506_07622.exists_global_stochastic_convergence_benchmark`,
  `Papers.arxiv_2506_07622.sim_stochastic_convergence`.

## Source correspondence

In `main.tex` (`arXiv:2506.07622v1`):
- Theorem IV.3 (`\label{thm:stochastics}`, lines 1202–1285):
  `uncertainty_under_repeated_measurements` (with trajectory-excited form
  `tendsto_integral_uncertainty_cumConsistentParams_zero` and almost-sure counterpart
  `ae_tendsto_uncertainty_cumConsistentParams_zero`).
- Section IV post-Theorem IV.3 consequence (lines 1287–1293, combining Lemma IV.2 `\label{lem:stop}`
  and Theorem IV.3 `\label{thm:stochastics}`): `tendsto_integral_sSup_uncertainty_zero`,
  `tendsto_integral_optimalityGap_zero`, `tendsto_integral_optimalityGap_zero_along_trajectory`.
- Section V (`\label{sec:sims}`, lines 1310–1495, Figures 1–2): `uniformNoiseMeasure`,
  `uniformNoiseProcess`, `exists_global_stochastic_convergence_benchmark`,
  `sim_stochastic_convergence`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_07622

open MeasureTheory ProbabilityTheory Filter Matrix Metric Set
open scoped Topology ENNReal

public section

/-! ### Pathwise Uncertainty Bounds and Monotonicity -/

section PathwiseUncertainty
variable {n k T : ℕ}

/-- Linear ball bound on `uncertainty`: when `γHat ∈ Γ`, `Γ` is bounded, and
`shiftedParamSet γHat Γ ⊆ closedBall 0 r`, we have
`0 ≤ uncertainty φ Γ y ≤ 2 * r * ‖WithLp.toLp 2 (basisVec φ y)‖`. -/
theorem uncertainty_le_of_shiftedParamSet_subset_closedBall
    (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) {γHat : Fin k → ℝ} {Γ : Set (Fin k → ℝ)}
    (hγHat : γHat ∈ Γ) (hBdd : Bornology.IsBounded Γ) {r : ℝ}
    (hsub : shiftedParamSet γHat Γ ⊆ closedBall 0 r) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ uncertainty φ Γ y ∧
      uncertainty φ Γ y ≤ 2 * r * ‖WithLp.toLp 2 (basisVec φ y)‖ := by
  refine ⟨uncertainty_nonneg φ hBdd ⟨γHat, hγHat⟩ y, ?_⟩
  rw [uncertainty_eq_supportFun_add φ hγHat hBdd y]
  have h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ shiftedParamSet γHat Γ :=
    zero_mem_shiftedParamSet hγHat
  set b : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (basisVec φ y)
  have h1 : supportFun (shiftedParamSet γHat Γ) b ≤ r * ‖b‖ :=
    supportFun_le_of_subset_closedBall h0 hsub b
  have h2 : supportFun (shiftedParamSet γHat Γ) (-b) ≤ r * ‖b‖ := by
    simpa only [norm_neg] using supportFun_le_of_subset_closedBall h0 hsub (-b)
  linarith

/-- Deterministic `Antitone` property of `m ↦ uncertainty φ (cumConsistentParams ... m) y`. -/
theorem antitone_uncertainty_cumConsistentParams
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k)
    (hW : ∀ j, W j ∈ quadSet P_mat) (y : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun m ↦ uncertainty φ (cumConsistentParams φ F P_mat γHat z W m) y) :=
  antitone_nat_of_succ_le fun _ ↦
    uncertainty_cumConsistentParams_succ_le γHat hP (fun j _ ↦ hW j) hrank0 y

/-- Almost-sure pathwise monotonicity of `uncertainty` along any random trajectory `z` starting
almost surely at `z₀`. -/
theorem ae_uncertainty_cumConsistentParams_succ_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat) (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hz0 : ∀ᵐ ω ∂P, z ω 0 = z₀) (y : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      uncertainty φ (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) (m + 1)) y ≤
        uncertainty φ (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) y := by
  filter_upwards [hz0, ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hz_ω hW_ω m
  have hr0 : (localFeatureMatrix φ F (z ω 0)).rank = k := by rw [hz_ω]; exact hrank0
  exact uncertainty_cumConsistentParams_succ_le (z := z ω) (W := fun j ↦ W j ω) (m := m)
    γHat hP (fun j _ ↦ hW_ω j) hr0 y

end PathwiseUncertainty

private lemma ae_cumConsistentParams_eq_singleton_zero_dim
    {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (F : Fin T → EuclideanSpace ℝ (Fin n))
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (γHat : Fin 0 → ℝ)
    {w₀ : Fin T → ℝ} (z₀ : EuclideanSpace ℝ (Fin n)) {W : ℕ → Ω → Fin T → ℝ}
    (hw₀ : w₀ ∈ quadSet P_mat) (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (m : ℕ) :
    ∀ᵐ ω ∂P, cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m = {γHat} := by
  filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
  exact Set.Subset.antisymm (fun γ _ ↦ Subsingleton.elim γ γHat)
    (Set.singleton_subset_iff.mpr (trueParam_mem_cumConsistentParams γHat _ fun j _ ↦ hW_ω j))

/-! ### Expected Uncertainty Convergence -/

section ExpectedUncertainty
variable {n k T : ℕ}

private lemma uncertainty_cumConsistentParams_le_initial
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (γHat : Fin k → ℝ)
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ)
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hz0 : z 0 = z₀) (hW0 : W 0 = w₀) (hW : ∀ j, W j ∈ quadSet P_mat)
    (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ uncertainty φ (cumConsistentParams φ F P_mat γHat z W m) y ∧
      uncertainty φ (cumConsistentParams φ F P_mat γHat z W m) y ≤
        uncertainty φ (consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
          (localFeatureMatrix φ F z₀)) y := by
  have hr0 : (localFeatureMatrix φ F (z 0)).rank = k := by rw [hz0]; exact hrank0
  have hBddm : Bornology.IsBounded (cumConsistentParams φ F P_mat γHat z W m) :=
    isBounded_cumConsistentParams γHat hP (hW 0) hr0 m
  have hγHat_m : γHat ∈ cumConsistentParams φ F P_mat γHat z W m :=
    trueParam_mem_cumConsistentParams γHat z fun j _ ↦ hW j
  have h0_eq : cumConsistentParams φ F P_mat γHat z W 0 =
      consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
        (localFeatureMatrix φ F z₀) := by
    rw [cumConsistentParams_zero, stepConsistentParams_def, stepMeasurement_def, hz0, hW0]
  refine ⟨uncertainty_nonneg φ hBddm ⟨γHat, hγHat_m⟩ y, ?_⟩
  rw [← h0_eq]
  exact antitone_uncertainty_cumConsistentParams hP hr0 hW y (Nat.zero_le m)

/-- A.e. strong measurability of `ω ↦ uncertainty φ (cumConsistentParams ... m) y` along
`onlineTrajectory`. -/
theorem aestronglyMeasurable_uncertainty_cumConsistentParams
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P)
    (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun ω ↦ uncertainty φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) y) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine aestronglyMeasurable_zero.congr ?_
    filter_upwards [ae_cumConsistentParams_eq_singleton_zero_dim φ F γHat z₀ hw₀ hW0 hW_unif m]
      with ω hsing
    simp [hsing]
  · have hkT : k ≤ T := by simpa [hrank0] using (localFeatureMatrix φ F z₀).rank_le_width
    have hT : 0 < T := hk.trans_le hkT
    by_cases hs0 : 0 < schurComp (regressionMatrix P_mat
        (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀) (localFeatureMatrix φ F z₀))
    · have hφ : ∀ i, Continuous (φ i) := continuous_basis_of_schurComp_pos hP hrank0 hstrict0 hs0
      have hcont : ContinuousOn (fun w : Fin m → Fin T → ℝ ↦
          uncertainty φ (cumParamsHist φ F P_mat γHat w₀ z₀ w) y) (openHistorySet P_mat m) :=
        (continuousOn_uncertainty_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ).comp
          (continuous_id.prodMk (continuous_const (y := y))).continuousOn
          fun w hw ↦ ⟨hw, trivial⟩
      have haes := aestronglyMeasurable_comp_prefix_of_continuousOn hT hP hW_unif hW_indep hcont
      refine haes.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [cumParamsHist_eq_cumConsistentParams φ F P_mat γHat z₀ (W := fun j ↦ W j ω) (hW0 ω) m]
    · push Not at hs0
      refine aestronglyMeasurable_zero.congr ?_
      filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
      exact (uncertainty_cumConsistentParams_eq_zero_of_schurComp_nonpos
        (z := onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (W := fun j ↦ W j ω) hP hrank0
        (onlineTrajectory_zero φ F P_mat γHat _ z₀) (hW0 ω) (fun j _ ↦ hW_ω j) hs0 y).symm

/-- Integrability of `ω ↦ uncertainty φ (cumConsistentParams ... m) y` at every step `m`. -/
theorem integrable_uncertainty_cumConsistentParams
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P)
    (m : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ uncertainty φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) y) P := by
  let C₀ := uncertainty φ (consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
    (localFeatureMatrix φ F z₀)) y
  refine Integrable.of_bound
    (aestronglyMeasurable_uncertainty_cumConsistentParams hP hrank0 hw₀ hstrict0 hW0
      hW_unif hW_indep m y) C₀ ?_
  filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
  have hbd := uncertainty_cumConsistentParams_le_initial γHat
    (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) hP hrank0
    (onlineTrajectory_zero φ F P_mat γHat (fun j ↦ W j ω) z₀) (hW0 ω) hW_ω m y
  rw [Real.norm_of_nonneg hbd.1]; exact hbd.2

/-- Monotonicity (`Antitone`) of expected uncertainty `m ↦ ∫ ω, uncertainty ... m y ∂P`. -/
theorem antitone_integral_uncertainty_cumConsistentParams
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) (y : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun m ↦ ∫ ω, uncertainty φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) y ∂P) := by
  refine antitone_nat_of_succ_le fun m ↦ integral_mono_ae
    (integrable_uncertainty_cumConsistentParams hP hrank0 hw₀ hstrict0 hW0 hW_unif hW_indep
      (m + 1) y)
    (integrable_uncertainty_cumConsistentParams hP hrank0 hw₀ hstrict0 hW0 hW_unif hW_indep m y) ?_
  filter_upwards [ae_uncertainty_cumConsistentParams_succ_le hP hrank0 hw₀ hW0 hW_unif
    (Filter.Eventually.of_forall fun ω ↦
      onlineTrajectory_zero φ F P_mat γHat (fun j ↦ W j ω) z₀) y] with ω hω
  exact hω m

/-- Almost-sure convergence of `uncertainty` to `0` at any evaluation point `y ∈ ℝ^n` under
trajectory-wide smallest singular value excitation `ha_traj`. -/
theorem ae_tendsto_uncertainty_cumConsistentParams_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ uncertainty φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) y)
      atTop (𝓝 0) := by
  have hae_balls : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ m : ℕ,
      shiftedParamSet γHat (cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
        closedBall 0 (1 / ((N : ℝ) + 1)) :=
    ae_all_iff.mpr fun N ↦ ae_shiftedParamSet_eventually_subset_closedBall hP hrank0 hw₀
      hstrict0 hW0 hW_unif hW_indep ha ha_traj (by positivity)
  filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif, hae_balls] with ω hW_ω hball_ω
  set z_ω := onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀
  set W_ω : ℕ → Fin T → ℝ := fun j ↦ W j ω
  have hr0 : (localFeatureMatrix φ F (z_ω 0)).rank = k := by
    dsimp only [z_ω]; rw [onlineTrajectory_zero]; exact hrank0
  set b_norm := ‖WithLp.toLp 2 (basisVec φ y)‖
  have hanti : Antitone (fun m ↦ uncertainty φ
      (cumConsistentParams φ F P_mat γHat z_ω W_ω m) y) :=
    antitone_uncertainty_cumConsistentParams hP hr0 hW_ω y
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * b_norm / ε)
  obtain ⟨m₀, hm₀⟩ := hball_ω N
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hbd_m₀ := uncertainty_le_of_shiftedParamSet_subset_closedBall φ
    (trueParam_mem_cumConsistentParams γHat z_ω fun j _ ↦ hW_ω j)
    (isBounded_cumConsistentParams (W := W_ω) γHat hP (hW_ω 0) hr0 m₀) hm₀ y
  have hnn_m : 0 ≤ uncertainty φ (cumConsistentParams φ F P_mat γHat z_ω W_ω m) y :=
    uncertainty_nonneg φ (isBounded_cumConsistentParams (W := W_ω) γHat hP (hW_ω 0) hr0 m)
      ⟨γHat, trueParam_mem_cumConsistentParams γHat z_ω fun j _ ↦ hW_ω j⟩ y
  have hlt : 2 * (1 / ((N : ℝ) + 1)) * b_norm < ε := by
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 2 * b_norm < ((N : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).mp (hN.trans (by linarith : (N : ℝ) < (N : ℝ) + 1))
    calc 2 * (1 / ((N : ℝ) + 1)) * b_norm = (2 * b_norm) / ((N : ℝ) + 1) := by ring
      _ < (((N : ℝ) + 1) * ε) / ((N : ℝ) + 1) := div_lt_div_of_pos_right h1 hN_pos
      _ = ε := mul_div_cancel_left₀ ε hN_pos.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_m]
  exact (hanti hm).trans_lt (hbd_m₀.2.trans_lt hlt)

/-- Expected uncertainty convergence `∫ ω, uncertainty ... m y ∂P → 0` under trajectory-wide
singular-value excitation `ha_traj`. -/
theorem tendsto_integral_uncertainty_cumConsistentParams_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun m ↦ ∫ ω, uncertainty φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) y ∂P)
      atTop (𝓝 0) := by
  let C₀ := uncertainty φ (consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
    (localFeatureMatrix φ F z₀)) y
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ C₀)
    (fun m ↦ aestronglyMeasurable_uncertainty_cumConsistentParams hP hrank0 hw₀ hstrict0
      hW0 hW_unif hW_indep m y)
    (integrable_const C₀)
    (fun m ↦ by
      filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
      have hbd := uncertainty_cumConsistentParams_le_initial γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) hP hrank0
        (onlineTrajectory_zero φ F P_mat γHat (fun j ↦ W j ω) z₀) (hW0 ω) hW_ω m y
      rw [Real.norm_of_nonneg hbd.1]; exact hbd.2)
    (ae_tendsto_uncertainty_cumConsistentParams_zero hP hrank0 hw₀ hstrict0 hW0 hW_unif
      hW_indep ha ha_traj y)
  simpa using hlim

/-- **Uncertainty under repeated measurements**: under the hypotheses of `online_gradient_descent`
together with independent uniform disturbances `W (j + 1) ~ Uniform(quadSet P_mat)` and global
singular-value excitation `∀ x, a ≤ smallestSingularValue (localFeatureMatrix φ F x)` (`a > 0`),
for every `y ∈ ℝ^n` the uncertainty `U(y; Γ_0 ∩ ⋯ ∩ Γ_m)` is integrable, decreases pathwise almost
surely and in expectation, and satisfies `lim_{m → ∞} E[U(y; Γ_0 ∩ ⋯ ∩ Γ_m)] = 0`. -/
theorem uncertainty_under_repeated_measurements
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank : ∀ x, (localFeatureMatrix φ F x).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_all : ∀ x, a ≤ smallestSingularValue (localFeatureMatrix φ F x))
    (hrun : ∀ᵐ ω ∂P, IsOnlineOptimizationRun φ F P_mat γHat (fun j ↦ W j ω) z₀ (z ω))
    (y : EuclideanSpace ℝ (Fin n)) :
    (∀ m, Integrable (fun ω ↦ uncertainty φ
      (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) y) P) ∧
    (∀ᵐ ω ∂P, ∀ m, uncertainty φ
      (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) (m + 1)) y ≤
        uncertainty φ (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) y) ∧
    Antitone (fun m ↦ ∫ ω, uncertainty φ
      (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) y ∂P) ∧
    Tendsto (fun m ↦ ∫ ω, uncertainty φ
      (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) y ∂P) atTop (𝓝 0) := by
  have hrank0 : (localFeatureMatrix φ F z₀).rank = k := hrank z₀
  have hae_eq : ∀ᵐ ω ∂P, z ω = onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀ := by
    filter_upwards [hrun, ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hω hW
    exact eq_onlineTrajectory_of_isOnlineOptimizationRun hP hF hrank0 hW
      (by simpa only [hW0 ω] using hstrict0) hω
  have ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ → (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)) :=
    fun _ _ _ _ ↦ ha_all _
  have hint : ∀ m, Integrable (fun ω ↦ uncertainty φ
      (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) y) P := fun m ↦ by
    refine (integrable_uncertainty_cumConsistentParams hP hrank0 hw₀ hstrict0 hW0 hW_unif
      hW_indep m y).congr ?_
    filter_upwards [hae_eq] with ω hω; rw [hω]
  have hint_eq : ∀ m, (∫ ω, uncertainty φ
      (cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) y ∂P) =
      ∫ ω, uncertainty φ (cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) y ∂P :=
    fun m ↦ integral_congr_ae (by filter_upwards [hae_eq] with ω hω; rw [hω])
  refine ⟨hint,
    ae_uncertainty_cumConsistentParams_succ_le hP hrank0 hw₀ hW0 hW_unif
      (by filter_upwards [hrun] with ω hω; exact (isOnlineOptimizationRun_iff.mp hω).1) y, ?_, ?_⟩
  · intro m₁ m₂ hm
    dsimp only
    rw [hint_eq m₁, hint_eq m₂]
    exact antitone_integral_uncertainty_cumConsistentParams hP hrank0 hw₀ hstrict0 hW0
      hW_unif hW_indep y hm
  · simp_rw [hint_eq]
    exact tendsto_integral_uncertainty_cumConsistentParams_zero hP hrank0 hw₀ hstrict0 hW0
      hW_unif hW_indep ha ha_traj y

end ExpectedUncertainty

/-! ### Expected Compact-Set Uncertainty and Optimality-Gap Convergence -/

section OptimalityGapConvergence
variable {n k T : ℕ}

private lemma optimalityGap_bounds_of_isCompact
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, Continuous (φ i))
    {Γ : Set (Fin k → ℝ)} (hΓ : IsCompact Γ) {γHat : Fin k → ℝ} (hγHat : γHat ∈ Γ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) (hS : IsCompact S) :
    0 ≤ sInf (phiUpper φ Γ '' S) - sInf (paramFun φ γHat '' S) ∧
      sInf (phiUpper φ Γ '' S) - sInf (paramFun φ γHat '' S) ≤
        sSup (uncertainty φ Γ '' S) := by
  have hcont_up : Continuous (phiUpper φ Γ) := continuous_phiUpper hφ hΓ.isBounded ⟨γHat, hγHat⟩
  have hcont_true : Continuous (paramFun φ γHat) := continuous_paramFun hφ γHat
  obtain ⟨zBar, hzBar, hminBar⟩ := hS.exists_isMinOn hS_ne hcont_up.continuousOn
  obtain ⟨zHat, hzHat, hminHat⟩ := hS.exists_isMinOn hS_ne hcont_true.continuousOn
  obtain ⟨_, hlo, hhi⟩ :=
    stopping_criterion_of_isCompact hφ hΓ hγHat hS hzBar hminBar hzHat hminHat
  have hup_eq : sInf (phiUpper φ Γ '' S) = phiUpper φ Γ zBar := by
    refine le_antisymm (csInf_le (hS.image hcont_up).bddBelow ⟨zBar, hzBar, rfl⟩)
      (le_csInf (hS_ne.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩; exact hminBar hy
  have htrue_eq : sInf (paramFun φ γHat '' S) = paramFun φ γHat zHat := by
    refine le_antisymm (csInf_le (hS.image hcont_true).bddBelow ⟨zHat, hzHat, rfl⟩)
      (le_csInf (hS_ne.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩; exact hminHat hy
  rw [hup_eq, htrue_eq]
  exact ⟨by linarith, by linarith⟩

/-- Expected uniform uncertainty `∫ ω, sSup (uncertainty φ Γ_m '' S) ∂P` on any nonempty compact
domain `S ⊆ ℝ^n` converges to `0` under trajectory-wide singular-value excitation. -/
theorem tendsto_integral_sSup_uncertainty_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) (hS : IsCompact S) :
    Tendsto (fun m ↦ ∫ ω, sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) ∂P)
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    symm; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_cumConsistentParams_eq_singleton_zero_dim φ F γHat z₀ hw₀ hW0 hW_unif m]
      with ω hsing
    have himg : uncertainty φ ({γHat} : Set (Fin 0 → ℝ)) '' S = {0} := by
      ext v
      simp only [Set.mem_image, uncertainty_singleton, exists_and_right, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hv⟩ ↦ hv.symm, fun hv ↦ ⟨hS_ne, hv.symm⟩⟩
    change sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) = 0
    rw [hsing, himg, csSup_singleton]
  · have hkT : k ≤ T := by simpa [hrank0] using (localFeatureMatrix φ F z₀).rank_le_width
    have hT : 0 < T := hk.trans_le hkT
    by_cases hs0 : 0 < schurComp (regressionMatrix P_mat
        (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀) (localFeatureMatrix φ F z₀))
    · have hφ : ∀ i, Continuous (φ i) := continuous_basis_of_schurComp_pos hP hrank0 hstrict0 hs0
      set Γ₀ := consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
        (localFeatureMatrix φ F z₀)
      have hΓ₀_comp : IsCompact Γ₀ :=
        (isCompact_consistentParams_iff_rank_eq hP
          ⟨γHat, trueParam_mem_consistentParams hw₀ rfl⟩).mpr hrank0
      let M₀ : ℝ := sSup (uncertainty φ Γ₀ '' S)
      have hU₀_comp : IsCompact (uncertainty φ Γ₀ '' S) :=
        hS.image (continuous_uncertainty hφ hΓ₀_comp.isBounded
          ⟨γHat, trueParam_mem_consistentParams hw₀ rfl⟩)
      have hnorm_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖WithLp.toLp 2 (basisVec φ y)‖) :=
        continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ by simpa only [basisVec_apply] using hφ i))
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hS.image hnorm_cont).isBounded
      have hB_le : ∀ y ∈ S, ‖WithLp.toLp 2 (basisVec φ y)‖ ≤ max B 0 := fun y hy ↦
        (le_trans (by simp) (hB _ ⟨y, hy, rfl⟩)).trans (le_max_left B 0)
      have haes : ∀ m, AEStronglyMeasurable (fun ω ↦
          sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S)) P := by
        intro m
        have hcont := continuousOn_sSup_uncertainty_cumParamsHist (m := m) hP hT hrank0 hw₀
          hstrict0 hφ hS_ne hS
        refine (aestronglyMeasurable_comp_prefix_of_continuousOn hT hP hW_unif hW_indep hcont).congr
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [cumParamsHist_eq_cumConsistentParams φ F P_mat γHat z₀ (W := fun j ↦ W j ω) (hW0 ω) m]
      have hdom : ∀ m, ∀ᵐ ω ∂P, ‖sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S)‖ ≤ M₀ := by
        intro m
        filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
        set z_ω := onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀
        set W_ω : ℕ → Fin T → ℝ := fun j ↦ W j ω
        have hr0 : (localFeatureMatrix φ F (z_ω 0)).rank = k := by
          dsimp only [z_ω]; rw [onlineTrajectory_zero]; exact hrank0
        set Γ_m := cumConsistentParams φ F P_mat γHat z_ω W_ω m
        have hcomp_m : IsCompact Γ_m :=
          isCompact_cumConsistentParams (W := W_ω) γHat hP (hW_ω 0) hr0 m
        have hγHat_m : γHat ∈ Γ_m := trueParam_mem_cumConsistentParams γHat z_ω fun j _ ↦ hW_ω j
        have hUm_comp : IsCompact (uncertainty φ Γ_m '' S) :=
          hS.image (continuous_uncertainty hφ hcomp_m.isBounded ⟨γHat, hγHat_m⟩)
        have ⟨y₀, hy₀⟩ := hS_ne
        have hnn : 0 ≤ sSup (uncertainty φ Γ_m '' S) :=
          (uncertainty_nonneg φ hcomp_m.isBounded ⟨γHat, hγHat_m⟩ y₀).trans
            (le_csSup hUm_comp.bddAbove ⟨y₀, hy₀, rfl⟩)
        have hle : sSup (uncertainty φ Γ_m '' S) ≤ M₀ := by
          refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
          exact (uncertainty_cumConsistentParams_le_initial γHat z_ω W_ω hP hrank0
            (onlineTrajectory_zero φ F P_mat γHat W_ω z₀) (hW0 ω) hW_ω m y).2.trans
            (le_csSup hU₀_comp.bddAbove ⟨y, hy, rfl⟩)
        rw [Real.norm_of_nonneg hnn]; exact hle
      have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦
          sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S))
          atTop (𝓝 0) := by
        have hae_balls : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ m : ℕ,
            shiftedParamSet γHat (cumConsistentParams φ F P_mat γHat
              (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
              closedBall 0 (1 / ((N : ℝ) + 1)) :=
          ae_all_iff.mpr fun N ↦ ae_shiftedParamSet_eventually_subset_closedBall hP hrank0 hw₀
            hstrict0 hW0 hW_unif hW_indep ha ha_traj (by positivity)
        filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif, hae_balls] with ω hW_ω hball_ω
        set z_ω := onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀
        set W_ω : ℕ → Fin T → ℝ := fun j ↦ W j ω
        have hr0 : (localFeatureMatrix φ F (z_ω 0)).rank = k := by
          dsimp only [z_ω]; rw [onlineTrajectory_zero]; exact hrank0
        set f : ℕ → ℝ := fun m ↦ sSup (uncertainty φ
          (cumConsistentParams φ F P_mat γHat z_ω W_ω m) '' S)
        have hcomp_m : ∀ m, IsCompact (uncertainty φ
            (cumConsistentParams φ F P_mat γHat z_ω W_ω m) '' S) :=
          fun m ↦ hS.image (continuous_uncertainty hφ
            (isCompact_cumConsistentParams (W := W_ω) γHat hP (hW_ω 0) hr0 m).isBounded
            ⟨γHat, trueParam_mem_cumConsistentParams γHat z_ω fun j _ ↦ hW_ω j⟩)
        have hf_anti : Antitone f := antitone_nat_of_succ_le fun m ↦ by
          refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
          exact (uncertainty_cumConsistentParams_succ_le (z := z_ω) (W := W_ω) (m := m) γHat hP
            (fun j _ ↦ hW_ω j) hr0 y).trans
            (le_csSup (hcomp_m m).bddAbove ⟨y, hy, rfl⟩)
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * max B 0 / ε)
        obtain ⟨m₀, hm₀⟩ := hball_ω N
        refine ⟨m₀, fun m hm ↦ ?_⟩
        have ⟨y₀, hy₀⟩ := hS_ne
        have hf_nn : 0 ≤ f m :=
          (uncertainty_nonneg φ (isBounded_cumConsistentParams (W := W_ω) γHat hP (hW_ω 0) hr0 m)
            ⟨γHat, trueParam_mem_cumConsistentParams γHat z_ω fun j _ ↦ hW_ω j⟩ y₀).trans
            (le_csSup (hcomp_m m).bddAbove ⟨y₀, hy₀, rfl⟩)
        have hf_m₀ : f m₀ ≤ 2 * (1 / ((N : ℝ) + 1)) * max B 0 := by
          refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
          have hbd := (uncertainty_le_of_shiftedParamSet_subset_closedBall φ
            (trueParam_mem_cumConsistentParams γHat z_ω fun j _ ↦ hW_ω j)
            (isBounded_cumConsistentParams (W := W_ω) γHat hP (hW_ω 0) hr0 m₀) hm₀ y).2
          exact hbd.trans (mul_le_mul_of_nonneg_left (hB_le y hy) (by positivity))
        have hlt : 2 * (1 / ((N : ℝ) + 1)) * max B 0 < ε := by
          have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have h1 : 2 * max B 0 < ((N : ℝ) + 1) * ε :=
            (div_lt_iff₀ hε).mp (hN.trans (by linarith : (N : ℝ) < (N : ℝ) + 1))
          calc 2 * (1 / ((N : ℝ) + 1)) * max B 0 = (2 * max B 0) / ((N : ℝ) + 1) := by ring
            _ < (((N : ℝ) + 1) * ε) / ((N : ℝ) + 1) := div_lt_div_of_pos_right h1 hN_pos
            _ = ε := mul_div_cancel_left₀ ε hN_pos.ne'
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hf_nn]
        exact (hf_anti hm).trans_lt (hf_m₀.trans_lt hlt)
      simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ M₀) haes
        (integrable_const M₀) hdom hae_lim
    · push Not at hs0
      refine tendsto_const_nhds.congr fun m ↦ ?_
      symm; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
      have hsing := cumConsistentParams_eq_singleton_of_schurComp_nonpos (m := m)
        (z := onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (W := fun j ↦ W j ω) hP hrank0
        (onlineTrajectory_zero φ F P_mat γHat _ z₀) (hW0 ω) (fun j _ ↦ hW_ω j) hs0
      have himg : uncertainty φ ({γHat} : Set (Fin k → ℝ)) '' S = {0} := by
        ext v
        simp only [Set.mem_image, uncertainty_singleton, exists_and_right, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, hv⟩ ↦ hv.symm, fun hv ↦ ⟨hS_ne, hv.symm⟩⟩
      change sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) = 0
      rw [hsing, himg, csSup_singleton]

/-- **Expected cautious optimality-gap convergence**: combining the compact-set stopping criterion
(`stopping_criterion_of_isCompact`) with expected uniform uncertainty decay shows that on any
nonempty compact domain `S ⊆ ℝ^n`, the optimality gap
`sInf (phiUpper φ Γ_m '' S) - sInf (paramFun φ γHat '' S)` is almost surely nonnegative, integrable,
and satisfies `lim_{m → ∞} E[min_{z ∈ S} φ⁺(z; Γ_m) - min_{z ∈ S} φ̂(z)] = 0`. -/
theorem tendsto_integral_optimalityGap_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) (hS : IsCompact S) :
    (∀ m, ∀ᵐ ω ∂P, 0 ≤ sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
        sInf (paramFun φ γHat '' S)) ∧
    (∀ m, Integrable (fun ω ↦ sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
        sInf (paramFun φ γHat '' S)) P) ∧
    Tendsto (fun m ↦ ∫ ω, (sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
        sInf (paramFun φ γHat '' S)) ∂P) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hae_zero : ∀ m, (fun ω ↦ sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
          sInf (paramFun φ γHat '' S)) =ᵐ[P] (fun _ : Ω ↦ (0 : ℝ)) := fun m ↦ by
      filter_upwards [ae_cumConsistentParams_eq_singleton_zero_dim φ F γHat z₀ hw₀ hW0 hW_unif m]
        with ω hsing
      have hfn : phiUpper φ ({γHat} : Set (Fin 0 → ℝ)) = paramFun φ γHat :=
        funext (phiUpper_singleton φ γHat)
      change sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
          sInf (paramFun φ γHat '' S) = 0
      rw [hsing, hfn, sub_self]
    refine ⟨fun m ↦ by filter_upwards [hae_zero m] with ω hω; rw [hω],
      fun m ↦ (integrable_zero Ω ℝ P).congr (hae_zero m).symm,
      tendsto_const_nhds.congr fun m ↦ (integral_eq_zero_of_ae (hae_zero m)).symm⟩
  · have hkT : k ≤ T := by simpa [hrank0] using (localFeatureMatrix φ F z₀).rank_le_width
    have hT : 0 < T := hk.trans_le hkT
    by_cases hs0 : 0 < schurComp (regressionMatrix P_mat
        (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀) (localFeatureMatrix φ F z₀))
    · have hφ : ∀ i, Continuous (φ i) := continuous_basis_of_schurComp_pos hP hrank0 hstrict0 hs0
      set Γ₀ := consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
        (localFeatureMatrix φ F z₀)
      have hΓ₀_comp : IsCompact Γ₀ :=
        (isCompact_consistentParams_iff_rank_eq hP
          ⟨γHat, trueParam_mem_consistentParams hw₀ rfl⟩).mpr hrank0
      let M₀ : ℝ := sSup (uncertainty φ Γ₀ '' S)
      have hU₀_comp : IsCompact (uncertainty φ Γ₀ '' S) :=
        hS.image (continuous_uncertainty hφ hΓ₀_comp.isBounded
          ⟨γHat, trueParam_mem_consistentParams hw₀ rfl⟩)
      have hae_sandwich : ∀ m, ∀ᵐ ω ∂P,
          0 ≤ sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
              sInf (paramFun φ γHat '' S) ∧
          sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
              sInf (paramFun φ γHat '' S) ≤
            sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
              (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) ∧
          sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
              (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) ≤
            M₀ := by
        intro m
        filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
        set z_ω := onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀
        set W_ω : ℕ → Fin T → ℝ := fun j ↦ W j ω
        have hr0 : (localFeatureMatrix φ F (z_ω 0)).rank = k := by
          dsimp only [z_ω]; rw [onlineTrajectory_zero]; exact hrank0
        have hcomp_m := isCompact_cumConsistentParams (W := W_ω) γHat hP (hW_ω 0) hr0 m
        have hγHat_m := trueParam_mem_cumConsistentParams (φ := φ) (F := F) (P := P_mat)
          (m := m) γHat z_ω fun j _ ↦ hW_ω j
        obtain ⟨h1, h2⟩ := optimalityGap_bounds_of_isCompact hφ hcomp_m hγHat_m hS_ne hS
        refine ⟨h1, h2, csSup_le (hS_ne.image _) ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact (uncertainty_cumConsistentParams_le_initial γHat z_ω W_ω hP hrank0
          (onlineTrajectory_zero φ F P_mat γHat W_ω z₀) (hW0 ω) hW_ω m y).2.trans
          (le_csSup hU₀_comp.bddAbove ⟨y, hy, rfl⟩)
      have haes_gap : ∀ m, AEStronglyMeasurable (fun ω ↦
          sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
          sInf (paramFun φ γHat '' S)) P := by
        intro m
        have hcont := (continuousOn_sInf_phiUpper_cumParamsHist (m := m) hP hT hrank0 hw₀
          hstrict0 hφ hS_ne hS).sub (continuousOn_const (c := sInf (paramFun φ γHat '' S)))
        refine (aestronglyMeasurable_comp_prefix_of_continuousOn hT hP hW_unif hW_indep hcont).congr
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.sub_apply]
        rw [cumParamsHist_eq_cumConsistentParams φ F P_mat γHat z₀ (W := fun j ↦ W j ω) (hW0 ω) m]
      have hint_gap : ∀ m, Integrable (fun ω ↦
          sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
          sInf (paramFun φ γHat '' S)) P := fun m ↦ by
        refine Integrable.of_bound (haes_gap m) M₀ ?_
        filter_upwards [hae_sandwich m] with ω ⟨h1, h2, h3⟩
        rw [Real.norm_of_nonneg h1]; exact h2.trans h3
      have hint_sup : ∀ m, Integrable (fun ω ↦
          sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S)) P := by
        intro m
        have hcont := continuousOn_sSup_uncertainty_cumParamsHist (m := m) hP hT hrank0 hw₀
          hstrict0 hφ hS_ne hS
        have haes_sup : AEStronglyMeasurable (fun ω ↦
            sSup (uncertainty φ (cumConsistentParams φ F P_mat γHat
              (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S)) P := by
          refine (aestronglyMeasurable_comp_prefix_of_continuousOn hT hP hW_unif hW_indep
            hcont).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [cumParamsHist_eq_cumConsistentParams φ F P_mat γHat z₀ (W := fun j ↦ W j ω) (hW0 ω) m]
        refine Integrable.of_bound haes_sup M₀ ?_
        filter_upwards [hae_sandwich m] with ω ⟨h1, h2, h3⟩
        rw [Real.norm_of_nonneg (h1.trans h2)]; exact h3
      refine ⟨fun m ↦ by filter_upwards [hae_sandwich m] with _ h; exact h.1, hint_gap, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_integral_sSup_uncertainty_zero hP hrank0 hw₀ hstrict0 hW0 hW_unif hW_indep
          ha ha_traj hS_ne hS)
        (fun m ↦ integral_nonneg_of_ae (by filter_upwards [hae_sandwich m] with _ h; exact h.1))
        (fun m ↦ integral_mono_ae (hint_gap m) (hint_sup m)
          (by filter_upwards [hae_sandwich m] with _ h; exact h.2.1))
    · push Not at hs0
      have hae_zero : ∀ m, (fun ω ↦ sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
            sInf (paramFun φ γHat '' S)) =ᵐ[P] (fun _ : Ω ↦ (0 : ℝ)) := fun m ↦ by
        filter_upwards [ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hW_ω
        have hsing := cumConsistentParams_eq_singleton_of_schurComp_nonpos (m := m)
          (z := onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (W := fun j ↦ W j ω) hP hrank0
          (onlineTrajectory_zero φ F P_mat γHat _ z₀) (hW0 ω) (fun j _ ↦ hW_ω j) hs0
        have hfn : phiUpper φ ({γHat} : Set (Fin k → ℝ)) = paramFun φ γHat :=
          funext (phiUpper_singleton φ γHat)
        change sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
            sInf (paramFun φ γHat '' S) = 0
        rw [hsing, hfn, sub_self]
      refine ⟨fun m ↦ by filter_upwards [hae_zero m] with ω hω; rw [hω],
        fun m ↦ (integrable_zero Ω ℝ P).congr (hae_zero m).symm,
        tendsto_const_nhds.congr fun m ↦ (integral_eq_zero_of_ae (hae_zero m)).symm⟩

/-- Arbitrary-run variant of `tendsto_integral_optimalityGap_zero` for any process `z` satisfying
`IsOnlineOptimizationRun` almost surely when `0 ∈ interior (convexHull ℝ (Set.range F))`. -/
theorem tendsto_integral_optimalityGap_zero_along_trajectory
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k) (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    (hrun : ∀ᵐ ω ∂P, IsOnlineOptimizationRun φ F P_mat γHat (fun j ↦ W j ω) z₀ (z ω))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) (hS : IsCompact S) :
    Tendsto (fun m ↦ ∫ ω, (sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
      (z ω) (fun j ↦ W j ω) m) '' S) - sInf (paramFun φ γHat '' S)) ∂P) atTop (𝓝 0) := by
  have hae_eq : ∀ᵐ ω ∂P, z ω = onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀ := by
    filter_upwards [hrun, ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hω hW
    exact eq_onlineTrajectory_of_isOnlineOptimizationRun hP hF hrank0 hW
      (by simpa only [hW0 ω] using hstrict0) hω
  have hint_eq : ∀ m, (∫ ω, (sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
      (z ω) (fun j ↦ W j ω) m) '' S) - sInf (paramFun φ γHat '' S)) ∂P) =
      ∫ ω, (sInf (phiUpper φ (cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) '' S) -
        sInf (paramFun φ γHat '' S)) ∂P :=
    fun m ↦ integral_congr_ae (by filter_upwards [hae_eq] with ω hω; rw [hω])
  simp_rw [hint_eq]
  exact (tendsto_integral_optimalityGap_zero hP hrank0 hw₀ hstrict0 hW0 hW_unif hW_indep
    ha ha_traj hS_ne hS).2.2

end OptimalityGapConvergence

/-! ### Canonical Product Probability Space and Stochastic Benchmarks -/

section ProductSpaceAndBenchmarks

/-- Infinite product probability measure `∏_{j : ℕ} volume[|quadSet P_mat]` on `ℕ → Fin T → ℝ`
modeling i.i.d. uniform measurement disturbances on `quadSet P_mat`. -/
noncomputable def uniformNoiseMeasure {T : ℕ}
    (P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) : Measure (ℕ → Fin T → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ volume[|quadSet P_mat])

/-- Definitional expansion of `uniformNoiseMeasure`. -/
lemma uniformNoiseMeasure_def {T : ℕ} (P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) :
    uniformNoiseMeasure P_mat = Measure.infinitePi (fun _ : ℕ ↦ volume[|quadSet P_mat]) := by rfl

/-- Canonical disturbance process on `ℕ → Fin T → ℝ` with deterministic initial sample `w₀` at
`j = 0` and coordinate projections `ω j` at steps `j + 1`. -/
def uniformNoiseProcess {T : ℕ} (w₀ : Fin T → ℝ) : ℕ → (ℕ → Fin T → ℝ) → Fin T → ℝ
  | 0, _ => w₀
  | j + 1, ω => ω j

/-- Initial value `uniformNoiseProcess w₀ 0 ω = w₀`. -/
@[simp, grind =] lemma uniformNoiseProcess_zero {T : ℕ} (w₀ : Fin T → ℝ)
    (ω : ℕ → Fin T → ℝ) : uniformNoiseProcess w₀ 0 ω = w₀ := by rfl

/-- Coordinate projection `uniformNoiseProcess w₀ (j + 1) ω = ω j` for `j : ℕ`. -/
@[simp, grind =] lemma uniformNoiseProcess_succ {T : ℕ} (w₀ : Fin T → ℝ)
    (j : ℕ) (ω : ℕ → Fin T → ℝ) : uniformNoiseProcess w₀ (j + 1) ω = ω j := by rfl

/-- Probability-measure property of `uniformNoiseMeasure P_mat` whenever `0 < T`,
`IsNoiseMatrix P_mat`, and `0 < schurComp P_mat`. -/
theorem isProbabilityMeasure_uniformNoiseMeasure {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    (hs : 0 < schurComp P_mat) : IsProbabilityMeasure (uniformNoiseMeasure P_mat) := by
  have : IsProbabilityMeasure (volume[|quadSet P_mat]) :=
    isProbabilityMeasure_cond_quadSet hT hP hs
  rw [uniformNoiseMeasure_def]; infer_instance

/-- Every step `uniformNoiseProcess w₀ (j + 1)` is uniformly distributed on `quadSet P_mat` under
`uniformNoiseMeasure P_mat`. -/
theorem isUniform_uniformNoiseProcess_succ {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    (hs : 0 < schurComp P_mat) (w₀ : Fin T → ℝ) (j : ℕ) :
    MeasureTheory.pdf.IsUniform (uniformNoiseProcess w₀ (j + 1)) (quadSet P_mat)
      (uniformNoiseMeasure P_mat) volume := by
  have : IsProbabilityMeasure (volume[|quadSet P_mat]) :=
    isProbabilityMeasure_cond_quadSet hT hP hs
  rw [uniformNoiseMeasure_def]
  change HasLaw (fun ω : ℕ → Fin T → ℝ ↦ ω j) (volume[|quadSet P_mat])
    (Measure.infinitePi (fun _ : ℕ ↦ volume[|quadSet P_mat]))
  exact ⟨(measurable_pi_apply j).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ volume[|quadSet P_mat]) j⟩

/-- Mutual independence of `(fun j : ℕ ↦ uniformNoiseProcess w₀ (j + 1))` under
`uniformNoiseMeasure P_mat`. -/
theorem iIndepFun_uniformNoiseProcess_succ {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    (hs : 0 < schurComp P_mat) (w₀ : Fin T → ℝ) :
    iIndepFun (fun j : ℕ ↦ uniformNoiseProcess w₀ (j + 1)) (uniformNoiseMeasure P_mat) := by
  have : IsProbabilityMeasure (volume[|quadSet P_mat]) :=
    isProbabilityMeasure_cond_quadSet hT hP hs
  rw [uniformNoiseMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ volume[|quadSet P_mat])
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

private lemma strictConvexOn_crossQuadBasis_of_pos {γ : Fin 2 → ℝ}
    (hγ0 : 0 < γ 0) (hγ1 : 0 < γ 1) :
    StrictConvexOn ℝ Set.univ (paramFun crossQuadBasis γ) := by
  have hexp : ∀ z : EuclideanSpace ℝ (Fin 2),
      paramFun crossQuadBasis γ z = (γ 0 + γ 1) + γ 0 * z 0 ^ 2 + γ 1 * z 1 ^ 2 := fun z ↦ by
    rw [paramFun_eq_sum, Fin.sum_univ_two, crossQuadBasis_def]; simp; ring
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hnorm_pos : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    have hsq : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  have hid : a * paramFun crossQuadBasis γ x + (1 - a) * paramFun crossQuadBasis γ y -
      paramFun crossQuadBasis γ (a • x + (1 - a) • y) =
      a * (1 - a) * (γ 0 * (x 0 - y 0) ^ 2 + γ 1 * (x 1 - y 1) ^ 2) := by
    simp only [hexp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpos_quad : 0 < γ 0 * (x 0 - y 0) ^ 2 + γ 1 * (x 1 - y 1) ^ 2 := by
    by_cases h0 : x 0 = y 0
    · have h1 : (x 1 - y 1) ^ 2 > 0 := by rw [h0, sub_self] at hnorm_pos; linarith
      nlinarith [sq_nonneg (x 0 - y 0)]
    · have h0_sq : 0 < (x 0 - y 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
      nlinarith [sq_nonneg (x 1 - y 1)]
  have hpos : 0 < a * (1 - a) * (γ 0 * (x 0 - y 0) ^ 2 + γ 1 * (x 1 - y 1) ^ 2) := by positivity
  simp only [smul_eq_mul]; linarith

/-- **Joint intended-domain non-vacuity witness for `uncertainty_under_repeated_measurements`**: on
the separable quadratic benchmark `(crossQuadBasis, crossStencil, energyNoiseMatrix 5 (1 / 4),
![1, 1], 0, 0)` in `ℝ²` (`n = 2, k = 2, T = 5`, `a = 1 / √3`) equipped with
`(uniformNoiseMeasure, uniformNoiseProcess)`, every hypothesis of
`uncertainty_under_repeated_measurements` holds simultaneously, and expected uncertainty converges
monotonically to `0` at every `y ∈ ℝ²`. -/
theorem exists_global_stochastic_convergence_benchmark :
    let P_mat := energyNoiseMatrix 5 (1 / 4)
    let γHat : Fin 2 → ℝ := ![1, 1]
    let w₀ : Fin 5 → ℝ := 0
    let z₀ : EuclideanSpace ℝ (Fin 2) := 0
    let P := uniformNoiseMeasure P_mat
    let W := uniformNoiseProcess w₀
    let z : (ℕ → Fin 5 → ℝ) → ℕ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      onlineTrajectory crossQuadBasis crossStencil P_mat γHat (fun j ↦ W j ω) z₀
    IsProbabilityMeasure P ∧
    IsNoiseMatrix P_mat ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range crossStencil)) ∧
    (∀ x, (localFeatureMatrix crossQuadBasis crossStencil x).rank = 2) ∧
    w₀ ∈ quadSet P_mat ∧
    (∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix crossQuadBasis crossStencil z₀ + w₀)
      (localFeatureMatrix crossQuadBasis crossStencil z₀),
      StrictConvexOn ℝ Set.univ (paramFun crossQuadBasis γ)) ∧
    (∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume) ∧
    iIndepFun (fun j : ℕ ↦ W (j + 1)) P ∧
    (∀ x, 1 / Real.sqrt 3 ≤
      smallestSingularValue (localFeatureMatrix crossQuadBasis crossStencil x)) ∧
    (∀ᵐ ω ∂P, IsOnlineOptimizationRun crossQuadBasis crossStencil P_mat γHat
      (fun j ↦ W j ω) z₀ (z ω)) ∧
    (∀ y, Antitone (fun m ↦ ∫ ω, uncertainty crossQuadBasis
        (cumConsistentParams crossQuadBasis crossStencil P_mat γHat (z ω) (fun j ↦ W j ω) m) y ∂P) ∧
      Tendsto (fun m ↦ ∫ ω, uncertainty crossQuadBasis
        (cumConsistentParams crossQuadBasis crossStencil P_mat γHat (z ω) (fun j ↦ W j ω) m) y ∂P)
        atTop (𝓝 0)) := by
  let P_mat := energyNoiseMatrix 5 (1 / 4)
  let γHat : Fin 2 → ℝ := ![1, 1]
  let w₀ : Fin 5 → ℝ := 0
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let P := uniformNoiseMeasure P_mat
  let W := uniformNoiseProcess w₀
  let z : (ℕ → Fin 5 → ℝ) → ℕ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    onlineTrajectory crossQuadBasis crossStencil P_mat γHat (fun j ↦ W j ω) z₀
  have hP : IsNoiseMatrix P_mat := isNoiseMatrix_energyNoiseMatrix (by norm_num)
  have hs : 0 < schurComp P_mat := by simp [P_mat, schurComp_energyNoiseMatrix]
  have hProb : IsProbabilityMeasure P := isProbabilityMeasure_uniformNoiseMeasure (by decide) hP hs
  have ha : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hrank : ∀ x, (localFeatureMatrix crossQuadBasis crossStencil x).rank = 2 := fun x ↦
    (smallestSingularValue_pos_iff_rank_eq (by decide) (by decide) _).mp
      (ha.trans_le (smallestSingularValue_crossQuadBasis_ge x))
  have hw₀ : w₀ ∈ quadSet P_mat := by
    rw [mem_quadSet_energyNoiseMatrix_iff]; simp [w₀]
  have hstrict0 : ∀ γ ∈ consistentParams P_mat
      (γHat ᵥ* localFeatureMatrix crossQuadBasis crossStencil z₀ + w₀)
      (localFeatureMatrix crossQuadBasis crossStencil z₀),
      StrictConvexOn ℝ Set.univ (paramFun crossQuadBasis γ) := by
    intro γ hγ
    rw [mem_consistentParams_iff, mem_quadSet_energyNoiseMatrix_iff] at hγ
    set v := γHat ᵥ* localFeatureMatrix crossQuadBasis crossStencil z₀ + w₀ -
      γ ᵥ* localFeatureMatrix crossQuadBasis crossStencil z₀
    have hv0 : v 1 - v 0 = 1 - γ 0 := by
      simp [v, γHat, w₀, z₀, paramFun_eq_sum, Fin.sum_univ_two, crossQuadBasis_def,
        crossStencil_def]; ring
    have hv1 : v 3 - v 0 = 1 - γ 1 := by
      simp [v, γHat, w₀, z₀, paramFun_eq_sum, Fin.sum_univ_two, crossQuadBasis_def,
        crossStencil_def]; ring
    have hdot : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 ≤ 1 / 4 := by
      simpa [dotProduct, Fin.sum_univ_five, sq] using hγ
    have hsq0 : (1 - γ 0) ^ 2 ≤ 1 / 2 := by
      rw [← hv0]; nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 2), sq_nonneg (v 3),
        sq_nonneg (v 4)]
    have hsq1 : (1 - γ 1) ^ 2 ≤ 1 / 2 := by
      rw [← hv1]; nlinarith [sq_nonneg (v 0 + v 3), sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 4)]
    have hγ0 : 0 < γ 0 := by nlinarith
    have hγ1 : 0 < γ 1 := by nlinarith
    exact strictConvexOn_crossQuadBasis_of_pos hγ0 hγ1
  have hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume :=
    isUniform_uniformNoiseProcess_succ (by decide) hP hs w₀
  have hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P :=
    iIndepFun_uniformNoiseProcess_succ (by decide) hP hs w₀
  have hrun : ∀ᵐ ω ∂P, IsOnlineOptimizationRun crossQuadBasis crossStencil P_mat γHat
      (fun j ↦ W j ω) z₀ (z ω) := by
    filter_upwards [ae_all_mem_quadSet (fun _ ↦ rfl) hw₀ hW_unif] with ω hW_ω
    exact isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn hP (by decide) (hrank z₀)
      hW_ω hstrict0
  refine ⟨hProb, hP, zero_mem_interior_convexHull_crossStencil, hrank, hw₀, hstrict0,
    hW_unif, hW_indep, smallestSingularValue_crossQuadBasis_ge, hrun, fun y ↦ ?_⟩
  have hthm := uncertainty_under_repeated_measurements (P := P) hP
    zero_mem_interior_convexHull_crossStencil hrank hw₀ hstrict0 (fun _ ↦ rfl) hW_unif hW_indep
    ha smallestSingularValue_crossQuadBasis_ge hrun y
  exact ⟨hthm.2.2.1, hthm.2.2.2⟩

/-- Uniform trajectory singular-value lower bound on the four-basis quadratic simulation benchmark:
because the first iterate `z 1` depends only on `(simInitPoint, simInitialNoise)`, there exists a
single deterministic constant `a > 0` bounding `smallestSingularValue` from below along every
bounded-noise online trajectory starting from `(simInitPoint, simInitialNoise)`. -/
theorem exists_uniform_pos_le_smallestSingularValue_simBasis :
    ∃ a > 0, ∀ (W_seq : ℕ → Fin 4 → ℝ), W_seq 0 = simInitialNoise →
      (∀ j, W_seq j ∈ quadSet simNoiseMatrix) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix simBasis simStencil
          (onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam W_seq simInitPoint
            m)) := by
  let W_ref : ℕ → Fin 4 → ℝ := fun _ ↦ simInitialNoise
  let z_ref := onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam
    W_ref simInitPoint
  let Γ₀ := consistentParams simNoiseMatrix
    (simTrueParam ᵥ* localFeatureMatrix simBasis simStencil simInitPoint + simInitialNoise)
    (localFeatureMatrix simBasis simStencil simInitPoint)
  let B : ℝ := max ‖simInitPoint‖ (Real.sqrt (max 0 (phiUpper simBasis Γ₀ (z_ref 1) - 1)))
  obtain ⟨a, ha_pos, ha_ball⟩ := exists_pos_le_smallestSingularValue_simBasis_on_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) B)
  refine ⟨a, ha_pos, fun W_seq hW0 hW_all m ↦ ha_ball _ ?_⟩
  set z := onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam W_seq simInitPoint
  have hstrict0 : ∀ γ ∈ Γ₀, StrictConvexOn ℝ Set.univ (paramFun simBasis γ) := by
    intro γ hγ
    have hmem : γ ∈ stepConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
        z W_seq 0 := by
      simpa [stepConsistentParams_def, stepMeasurement_def, z, hW0, Γ₀] using hγ
    exact (strictConvexOn_of_mem_stepConsistentParams_simInitialNoise z hW0 hmem).2
  have hrun : IsOnlineOptimizationRun simBasis simStencil simNoiseMatrix simTrueParam
      W_seq simInitPoint z :=
    isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn isNoiseMatrix_simNoiseMatrix
      (by decide) (rank_localFeatureMatrix_simBasis simInitPoint) hW_all
      (by simpa [hW0, Γ₀] using hstrict0)
  have hz1_eq : z 1 = z_ref 1 := by
    have h1 := trajHist_eq_onlineTrajectory (m := 0) simBasis simStencil simNoiseMatrix
      simTrueParam simInitPoint hW0 (Nat.le_refl 1)
    have h2 := trajHist_eq_onlineTrajectory (m := 0) simBasis simStencil simNoiseMatrix
      simTrueParam simInitPoint (rfl : W_ref 0 = simInitialNoise) (Nat.le_refl 1)
    have hfin_eq : (fun j : Fin 0 ↦ W_seq (j.1 + 1)) =
        (fun j : Fin 0 ↦ W_ref (j.1 + 1)) := Subsingleton.elim _ _
    dsimp only [z, z_ref]
    rw [← h1, ← h2, hfin_eq]
  have hΓ0_eq : cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam z W_seq 0 =
      Γ₀ := by
    rw [cumConsistentParams_zero, stepConsistentParams_def, stepMeasurement_def]
    dsimp only [z, Γ₀]
    rw [onlineTrajectory_zero, hW0]
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases m with _ | m
  · dsimp only [z]; rw [onlineTrajectory_zero]; exact le_max_left _ _
  · have hub := online_trueParam_le_phiUpper simTrueParam isNoiseMatrix_simNoiseMatrix
      (rank_localFeatureMatrix_simBasis (z 0)) hW_all m
    have hmono := online_phiUpper_antitone isNoiseMatrix_simNoiseMatrix
      zero_mem_interior_convexHull_simStencil (rank_localFeatureMatrix_simBasis (z 0)) hW_all hrun
      (Nat.zero_le m)
    dsimp only at hmono
    rw [paramFun_simTrueParam] at hub
    rw [hΓ0_eq, hz1_eq] at hmono
    have hsq : ‖z (m + 1)‖ ^ 2 ≤ max 0 (phiUpper simBasis Γ₀ (z_ref 1) - 1) :=
      (le_of_not_gt fun hgt ↦ by linarith).trans (le_max_right 0 _)
    rw [← Real.sqrt_sq (norm_nonneg (z (m + 1)))]
    exact (Real.sqrt_le_sqrt hsq).trans (le_max_right _ _)

/-- **Stochastic convergence on the four-basis quadratic simulation benchmark**: contrasting with
the constant-noise non-convergence of `sim_adversarial_noise_nonconvergence`, under i.i.d. uniform
noise on `quadSet simNoiseMatrix` (`P = uniformNoiseMeasure simNoiseMatrix`,
`W = uniformNoiseProcess simInitialNoise`):
1. almost surely `⋂ m, Γ_m(ω) = {simTrueParam}`;
2. for every `y ∈ ℝ²`, expected uncertainty decreases monotonically and converges to `0`;
3. for every nonempty compact domain `S ⊆ ℝ²`, the expected cautious optimality gap
   `∫ ω, (sInf (phiUpper simBasis Γ_m '' S) - sInf (paramFun simBasis simTrueParam '' S)) ∂P`
   converges to `0`. -/
theorem sim_stochastic_convergence :
    let P := uniformNoiseMeasure simNoiseMatrix
    let W := uniformNoiseProcess simInitialNoise
    let z : (ℕ → Fin 4 → ℝ) → ℕ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam (fun j ↦ W j ω) simInitPoint
    IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, IsOnlineOptimizationRun simBasis simStencil simNoiseMatrix simTrueParam
      (fun j ↦ W j ω) simInitPoint (z ω)) ∧
    (∀ᵐ ω ∂P,
      (⋂ m : ℕ, cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
        (z ω) (fun j ↦ W j ω) m) = {simTrueParam}) ∧
    (∀ y, Antitone (fun m ↦ ∫ ω, uncertainty simBasis
        (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
          (z ω) (fun j ↦ W j ω) m) y ∂P) ∧
      Tendsto (fun m ↦ ∫ ω, uncertainty simBasis
        (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
          (z ω) (fun j ↦ W j ω) m) y ∂P) atTop (𝓝 0)) ∧
    (∀ {S : Set (EuclideanSpace ℝ (Fin 2))}, S.Nonempty → IsCompact S →
      Tendsto (fun m ↦ ∫ ω, (sInf (phiUpper simBasis
        (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
          (z ω) (fun j ↦ W j ω) m) '' S) -
        sInf (paramFun simBasis simTrueParam '' S)) ∂P) atTop (𝓝 0)) := by
  let P := uniformNoiseMeasure simNoiseMatrix
  let W := uniformNoiseProcess simInitialNoise
  let z : (ℕ → Fin 4 → ℝ) → ℕ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam (fun j ↦ W j ω) simInitPoint
  have hP : IsNoiseMatrix simNoiseMatrix := isNoiseMatrix_simNoiseMatrix
  have hs : 0 < schurComp simNoiseMatrix := by
    simp [simNoiseMatrix_def, schurComp_energyNoiseMatrix]
  have hProb : IsProbabilityMeasure P := isProbabilityMeasure_uniformNoiseMeasure (by decide) hP hs
  have hrank0 : (localFeatureMatrix simBasis simStencil simInitPoint).rank = 4 :=
    rank_localFeatureMatrix_simBasis simInitPoint
  have hw₀ : simInitialNoise ∈ quadSet simNoiseMatrix := simInitialNoise_mem_quadSet
  have hstrict0 : ∀ γ ∈ consistentParams simNoiseMatrix
      (simTrueParam ᵥ* localFeatureMatrix simBasis simStencil simInitPoint + simInitialNoise)
      (localFeatureMatrix simBasis simStencil simInitPoint),
      StrictConvexOn ℝ Set.univ (paramFun simBasis γ) := by
    intro γ hγ
    let W_ref : ℕ → Fin 4 → ℝ := fun _ ↦ simInitialNoise
    let z_ref := onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam
      W_ref simInitPoint
    have hmem : γ ∈ stepConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
        z_ref W_ref 0 := by
      simpa [stepConsistentParams_def, stepMeasurement_def, z_ref, W_ref] using hγ
    exact (strictConvexOn_of_mem_stepConsistentParams_simInitialNoise z_ref rfl hmem).2
  have hW_unif : ∀ j : ℕ,
      MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet simNoiseMatrix) P volume :=
    isUniform_uniformNoiseProcess_succ (by decide) hP hs simInitialNoise
  have hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P :=
    iIndepFun_uniformNoiseProcess_succ (by decide) hP hs simInitialNoise
  obtain ⟨a, ha_pos, ha_traj⟩ := exists_uniform_pos_le_smallestSingularValue_simBasis
  have hrun : ∀ᵐ ω ∂P, IsOnlineOptimizationRun simBasis simStencil simNoiseMatrix simTrueParam
      (fun j ↦ W j ω) simInitPoint (z ω) := by
    filter_upwards [ae_all_mem_quadSet (fun _ ↦ rfl) hw₀ hW_unif] with ω hW_ω
    exact isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn hP (by decide) hrank0
      hW_ω hstrict0
  refine ⟨hProb, hrun,
    ae_iInter_cumConsistentParams_eq_singleton (P := P) hP hrank0 hw₀ hstrict0
      (fun _ ↦ rfl) hW_unif hW_indep ha_pos ha_traj,
    fun y ↦ ⟨antitone_integral_uncertainty_cumConsistentParams (P := P) hP hrank0 hw₀ hstrict0
      (fun _ ↦ rfl) hW_unif hW_indep y,
      tendsto_integral_uncertainty_cumConsistentParams_zero (P := P) hP hrank0 hw₀ hstrict0
        (fun _ ↦ rfl) hW_unif hW_indep ha_pos ha_traj y⟩,
    fun hS_ne hS ↦ (tendsto_integral_optimalityGap_zero (P := P) hP hrank0 hw₀ hstrict0
      (fun _ ↦ rfl) hW_unif hW_indep ha_pos ha_traj hS_ne hS).2.2⟩

end ProductSpaceAndBenchmarks

end

end Papers.arxiv_2506_07622
