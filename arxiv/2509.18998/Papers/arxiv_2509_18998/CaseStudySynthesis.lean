module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Schenk, Jacobo Ayensa Jiménez,
   and Ignacio Romero, "Bayesian Calibration and Model Assessment of Cell Migration Dynamics with
   Surrogate Model Integration", arXiv:2509.18998 (v1), https://arxiv.org/abs/2509.18998v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2509_18998.GoverningPDE
public import Papers.arxiv_2509_18998.DiscrepancyAndPriors

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Sequences

/-!
# End-to-End Glioblastoma PDE and Bayesian Calibration Synthesis

Synthesizes all six preceding modules of the `arXiv:2509.18998v1` formalization
(`ModelCorrections`, `GoverningPDE`, `ErrorAndPosteriorStats`, `CalibrationDesign`,
`CalibrationStrategies`, and `DiscrepancyAndPriors`) into an end-to-end pipeline connecting the
classical microfluidic glioblastoma PDE forward operator across $[0.1, 6]^4$, uniform prior
measurability, Latin hypercube surrogate calibration (BI, BCE, BCD, BCED), and Kennedy–O'Hagan
continuous profile $L^2$ error decomposition:

1. **Uniqueness and continuity of the fundamental Robin wave number**:
   strict monotonicity of `Papers.arxiv_2509_18998.robinResidual` on $[0, \pi / L]$, uniqueness
   of `Papers.arxiv_2509_18998.robinWaveNumber` as the unique root on $[0, \pi / L]$, and
   continuity of $j \mapsto \kappa(D_n, j, L)$ on $(0, +\infty)$.
2. **Parametric anoxic GBM forward operator and uniform nominal box prior**:
   `Papers.arxiv_2509_18998.gbmAnoxicForward` linking `parametricForwardProfile` directly to
   `anoxicRobinLive`, `withTheta`, and `CalibrationTheta.equivLp`; continuity in
   $\boldsymbol{\theta}$ on $\{ \boldsymbol{\theta} \mid \theta_3 > 0 \}$ (and on $[0.1, 6]^4$) and
   in $x$; construction of the uniform probability prior
   `Papers.arxiv_2509_18998.nominalThetaPrior` on $[0.1, 6]^4$; and almost-everywhere strong
   measurability of `modelEvalLp (gbmAnoxicForward p A T) xs`.
3. **End-to-end case-study synthesis (`gbm_caseStudy_end_to_end_synthesis`)**:
   simultaneously verifying constitutive go-or-grow and Michaelis–Menten axioms, classical Robin
   IBVP solvability, mass balance, and extravasation across $[0.1, 6]^4$, stratified LHS surrogate
   interpolation, Appendix B empirical Bayes hyperpriors, Loewner covariance ordering, BI
   MAP–mismatch equivalence, posterior properness of all four Bayesian strategies (BI, BCE, BCD,
   BCED) for the actual GBM PDE forward operator under `nominalThetaPrior`, and continuous
   $L^2$ Kennedy–O'Hagan discrepancy cancellation on $[0, 2]$.

## Main declarations

* `Papers.arxiv_2509_18998.strictMonoOn_robinResidual`,
  `Papers.arxiv_2509_18998.robinWaveNumber_unique`,
  `Papers.arxiv_2509_18998.continuousOn_robinWaveNumber`.
* `Papers.arxiv_2509_18998.gbmAnoxicForward`,
  `Papers.arxiv_2509_18998.gbmAnoxicForward_def`,
  `Papers.arxiv_2509_18998.gbmAnoxicForward_apply`,
  `Papers.arxiv_2509_18998.continuousOn_gbmAnoxicForward`,
  `Papers.arxiv_2509_18998.continuousOn_gbmAnoxicForward_nominalThetaBox`,
  `Papers.arxiv_2509_18998.continuous_gbmAnoxicForward_space`,
  `Papers.arxiv_2509_18998.nominalThetaPrior`,
  `Papers.arxiv_2509_18998.nominalThetaPrior_def`,
  `Papers.arxiv_2509_18998.isProbabilityMeasure_nominalThetaPrior`,
  `Papers.arxiv_2509_18998.ae_mem_nominalThetaBox_nominalThetaPrior`,
  `Papers.arxiv_2509_18998.aestronglyMeasurable_modelEvalLp_gbmAnoxicForward`.
* `Papers.arxiv_2509_18998.gbm_caseStudy_end_to_end_synthesis`.

## Source correspondence

* `ex_article.tex` (`arXiv:2509.18998v1`):
  * Sections 2.1–2.4 (`\label{sec-cell}`, Eq. (2.8)):
    `strictMonoOn_robinResidual`, `robinWaveNumber_unique`, `continuousOn_robinWaveNumber`,
    `gbmAnoxicForward`, `continuousOn_gbmAnoxicForward`, `continuous_gbmAnoxicForward_space`.
  * Sections 3.1–3.5, 4.1–4.2, and Appendix B:
    `nominalThetaPrior`, `aestronglyMeasurable_modelEvalLp_gbmAnoxicForward`,
    `gbm_caseStudy_end_to_end_synthesis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_18998

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Uniqueness and Continuity of the Fundamental Robin Wave Number -/

section RobinWaveNumberRegularity

/-- For positive $D_n, j, L > 0$, the transcendental Robin eigenvalue residual
$\kappa \mapsto \kappa j D_n \sin(\kappa L / 2) - \cos(\kappa L / 2)$ is strictly increasing on
$[0, \pi / L]$. -/
theorem strictMonoOn_robinResidual {dN j L : ℝ} (hdN : 0 < dN) (hj : 0 < j) (hL : 0 < L) :
    StrictMonoOn (robinResidual dN j L) (Icc 0 (Real.pi / L)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hκ₁_nn : 0 ≤ κ₁ := hκ₁.1
  have h1_nn : 0 ≤ κ₁ * L / 2 := by positivity
  have h2_le : κ₂ * L / 2 ≤ Real.pi / 2 := by
    calc κ₂ * L / 2 ≤ (Real.pi / L) * L / 2 := by gcongr; exact hκ₂.2
      _ = Real.pi / 2 := by field_simp [hL.ne']
  have harg_lt : κ₁ * L / 2 < κ₂ * L / 2 := by nlinarith
  have hsin_lt : Real.sin (κ₁ * L / 2) < Real.sin (κ₂ * L / 2) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], harg_lt.le.trans h2_le⟩
      ⟨by linarith [Real.pi_pos], h2_le⟩ harg_lt
  have hsin1_nn : 0 ≤ Real.sin (κ₁ * L / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1_nn (harg_lt.le.trans (h2_le.trans hpi2))
  have hsin2_pos : 0 < Real.sin (κ₂ * L / 2) := hsin1_nn.trans_lt hsin_lt
  have hcos_lt : Real.cos (κ₂ * L / 2) < Real.cos (κ₁ * L / 2) :=
    Real.strictAntiOn_cos ⟨h1_nn, harg_lt.le.trans (h2_le.trans hpi2)⟩
      ⟨h1_nn.trans harg_lt.le, h2_le.trans hpi2⟩ harg_lt
  have hcoeff_pos : 0 < j * dN * Real.sin (κ₂ * L / 2) := mul_pos (mul_pos hj hdN) hsin2_pos
  have hmul_lt :
      κ₁ * j * dN * Real.sin (κ₁ * L / 2) < κ₂ * j * dN * Real.sin (κ₂ * L / 2) :=
    calc κ₁ * j * dN * Real.sin (κ₁ * L / 2)
      _ ≤ κ₁ * j * dN * Real.sin (κ₂ * L / 2) :=
        mul_le_mul_of_nonneg_left hsin_lt.le (by positivity)
      _ = κ₁ * (j * dN * Real.sin (κ₂ * L / 2)) := by ring
      _ < κ₂ * (j * dN * Real.sin (κ₂ * L / 2)) := mul_lt_mul_of_pos_right hlt hcoeff_pos
      _ = κ₂ * j * dN * Real.sin (κ₂ * L / 2) := by ring
  rw [robinResidual_def, robinResidual_def]
  linarith

/-- For $D_n, j, L > 0$ and $\kappa \in [0, \pi / L]$, `robinWaveNumber dN j L` is the unique
root of `robinResidual dN j L κ = 0`. -/
theorem robinWaveNumber_unique {dN j L κ : ℝ} (hdN : 0 < dN) (hj : 0 < j) (hL : 0 < L)
    (hκ : κ ∈ Icc 0 (Real.pi / L)) :
    robinResidual dN j L κ = 0 ↔ κ = robinWaveNumber dN j L := by
  have hspec := robinWaveNumber_spec hdN hj hL
  have hκ0_mem : robinWaveNumber dN j L ∈ Icc 0 (Real.pi / L) := Ioo_subset_Icc_self hspec.1
  have hres0 : robinResidual dN j L (robinWaveNumber dN j L) = 0 := by
    rw [robinResidual_def]
    linarith [hspec.2]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hres0⟩
  exact (strictMonoOn_robinResidual hdN hj hL).injOn hκ hκ0_mem (h.trans hres0.symm)

/-- For fixed $D_n, L > 0$, the fundamental Robin spatial wave number $j \mapsto \kappa(D_n, j, L)$
is continuous on $(0, +\infty)$. -/
theorem continuousOn_robinWaveNumber {dN L : ℝ} (hdN : 0 < dN) (hL : 0 < L) :
    ContinuousOn (fun j ↦ robinWaveNumber dN j L) (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro j₀ hj₀
  change Tendsto (fun j ↦ robinWaveNumber dN j L) (𝓝 j₀) (𝓝 (robinWaveNumber dN j₀ L))
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  have hu_pos : ∀ᶠ n in atTop, u n ∈ Ioi 0 := hu (isOpen_Ioi.mem_nhds hj₀)
  have hfreq_both : ∃ᶠ n in atTop, 0 < u n ∧ robinWaveNumber dN (u n) L ∉ U :=
    (hfreq.and_eventually hu_pos).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extraction_of_frequently_atTop hfreq_both
  have hmem_Icc : ∀ k, robinWaveNumber dN (u (ψ k)) L ∈ Icc 0 (Real.pi / L) := fun k ↦
    Ioo_subset_Icc_self (robinWaveNumber_spec hdN (hψ_prop k).1 hL).1
  obtain ⟨κ, hκ_mem, φ, hφ_mono, hκ_lim⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
  have hu_sub : Tendsto (fun k ↦ u (ψ (φ k))) atTop (𝓝 j₀) :=
    hu.comp (hψ_mono.comp hφ_mono).tendsto_atTop
  have hres_cont : Continuous (fun p : ℝ × ℝ ↦ robinResidual dN p.1 L p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ robinResidual dN p.1 L p.2) = fun p : ℝ × ℝ ↦
        p.2 * p.1 * dN * Real.sin (p.2 * L / 2) - Real.cos (p.2 * L / 2) from
      funext fun p ↦ robinResidual_def dN p.1 L p.2]
    fun_prop
  have hres_lim :
      Tendsto (fun k ↦ robinResidual dN (u (ψ (φ k))) L (robinWaveNumber dN (u (ψ (φ k))) L))
        atTop (𝓝 (robinResidual dN j₀ L κ)) :=
    (hres_cont.tendsto (j₀, κ)).comp (hu_sub.prodMk_nhds hκ_lim)
  have hres_zero :
      ∀ k, robinResidual dN (u (ψ (φ k))) L (robinWaveNumber dN (u (ψ (φ k))) L) = 0 := fun k ↦ by
    rw [robinResidual_def]
    linarith [(robinWaveNumber_spec hdN (hψ_prop (φ k)).1 hL).2]
  have hres_eq : robinResidual dN j₀ L κ = 0 :=
    tendsto_nhds_unique hres_lim (by simp [hres_zero])
  have hκ_eq : κ = robinWaveNumber dN j₀ L :=
    (robinWaveNumber_unique hdN hj₀ hL hκ_mem).mp hres_eq
  rw [hκ_eq] at hκ_lim
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hκ_lim hU)
  exact (hψ_prop (φ K)).2 (hK K le_rfl)

end RobinWaveNumberRegularity

/-! ### 2. Parametric Anoxic GBM Forward Operator and Uniform Nominal Box Prior -/

section ForwardModelAndPrior

/-- Parametric anoxic glioblastoma forward profile
$\eta(x; \boldsymbol{\theta}) = \hat{u}(x, T; \boldsymbol{\theta})$ (Section 2.4, Eq. (2.8))
evaluating `anoxicRobinLive` at updated PDE parameters `p.withTheta` over
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def gbmAnoxicForward (p : GbmPdeParams) (A T x : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  parametricForwardProfile
    (fun θv ↦ anoxicRobinLive (p.withTheta (CalibrationTheta.equivLp.symm θv)) A) T x θ

theorem gbmAnoxicForward_def (p : GbmPdeParams) (A T x : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    gbmAnoxicForward p A T x θ =
      parametricForwardProfile
        (fun θv ↦ anoxicRobinLive (p.withTheta (CalibrationTheta.equivLp.symm θv)) A) T x θ :=
  rfl

@[simp, grind =]
theorem gbmAnoxicForward_apply (p : GbmPdeParams) (A T x : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    gbmAnoxicForward p A T x θ =
      anoxicRobinLive (p.withTheta (CalibrationTheta.equivLp.symm θ)) A x T :=
  rfl

/-- Parameter continuity of `gbmAnoxicForward p A T x` on `{θ : EuclideanSpace ℝ (Fin 4) | 0 < θ 3}`
whenever `0 < p.dN` and `0 < p.L`. -/
theorem continuousOn_gbmAnoxicForward {p : GbmPdeParams} (hp_dN : 0 < p.dN) (hp_L : 0 < p.L)
    (A T x : ℝ) :
    ContinuousOn (gbmAnoxicForward p A T x) {θ : EuclideanSpace ℝ (Fin 4) | 0 < θ 3} := by
  have hκ : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ robinWaveNumber p.dN (θ 3) p.L)
      {θ : EuclideanSpace ℝ (Fin 4) | 0 < θ 3} :=
    (continuousOn_robinWaveNumber hp_dN hp_L).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).continuousOn (fun _ hθ ↦ hθ)
  have heq : gbmAnoxicForward p A T x = fun θ : EuclideanSpace ℝ (Fin 4) ↦
      A * Real.exp (-(p.dN * robinWaveNumber p.dN (θ 3) p.L ^ 2 + anoxicDeathRate p) * T) *
        Real.cos (robinWaveNumber p.dN (θ 3) p.L * (x - p.L / 2)) := by
    ext θ
    rw [gbmAnoxicForward_apply, anoxicRobinLive_def,
      anoxicDecayRate_def, anoxicDeathRate_def, anoxicDeathRate_def,
      GbmPdeParams.withTheta_dN, GbmPdeParams.withTheta_j, GbmPdeParams.withTheta_L,
      GbmPdeParams.withTheta_tauD, GbmPdeParams.withTheta_h2, GbmPdeParams.withTheta_deltaH2,
      CalibrationTheta.equivLp_symm_apply]
  rw [heq]
  exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
    ((((hκ.pow 2).const_mul p.dN).add continuousOn_const).neg.mul continuousOn_const))).mul
    (Real.continuous_cos.comp_continuousOn (hκ.mul continuousOn_const))

/-- Continuity of `gbmAnoxicForward p A T x` on the Appendix B.1 nominal box `[0.1, 6]^4` whenever
`0 < p.dN` and `0 < p.L`. -/
theorem continuousOn_gbmAnoxicForward_nominalThetaBox {p : GbmPdeParams} (hp_dN : 0 < p.dN)
    (hp_L : 0 < p.L) (A T x : ℝ) :
    ContinuousOn (gbmAnoxicForward p A T x)
      {θ : EuclideanSpace ℝ (Fin 4) | θ.ofLp ∈ nominalThetaBox} :=
  (continuousOn_gbmAnoxicForward hp_dN hp_L A T x).mono fun _ hθ ↦ by
    rw [nominalThetaBox_def] at hθ
    exact lt_of_lt_of_le (by norm_num) (hθ 3 (Set.mem_univ 3)).1

/-- Spatial continuity of `x ↦ gbmAnoxicForward p A T x θ` for all parameters `p, A, T, θ`. -/
theorem continuous_gbmAnoxicForward_space (p : GbmPdeParams) (A T : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) :
    Continuous (fun x ↦ gbmAnoxicForward p A T x θ) := by
  have heq : (fun x ↦ gbmAnoxicForward p A T x θ) = fun x ↦
      A * Real.exp (-anoxicDecayRate (p.withTheta (CalibrationTheta.equivLp.symm θ)) * T) *
        Real.cos (robinWaveNumber (p.withTheta (CalibrationTheta.equivLp.symm θ)).dN
          (p.withTheta (CalibrationTheta.equivLp.symm θ)).j
          (p.withTheta (CalibrationTheta.equivLp.symm θ)).L *
          (x - (p.withTheta (CalibrationTheta.equivLp.symm θ)).L / 2)) := by
    ext x
    rw [gbmAnoxicForward_apply, anoxicRobinLive_def]
  rw [heq]
  fun_prop

/-- Uniform probability prior on the Appendix B.1 nominal parameter hypercube
$[0.1, 6]^4 \subset \mathbb{R}^4$ pushed forward to `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def nominalThetaPrior : Measure (EuclideanSpace ℝ (Fin 4)) :=
  (Measure.pi (fun _ : Fin 4 ↦
    ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0.1 : ℝ) 6))).map
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))

theorem nominalThetaPrior_def :
    nominalThetaPrior =
      (Measure.pi (fun _ : Fin 4 ↦
        ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0.1 : ℝ) 6))).map
          (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) :=
  rfl

private lemma isProbabilityMeasure_cond_Icc_nominal :
    IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0.1 : ℝ) 6)) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- `nominalThetaPrior` is a probability measure on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isProbabilityMeasure_nominalThetaPrior : IsProbabilityMeasure nominalThetaPrior := by
  have hcoord : IsProbabilityMeasure
      (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0.1 : ℝ) 6)) :=
    isProbabilityMeasure_cond_Icc_nominal
  rw [nominalThetaPrior_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurable.aemeasurable).mpr inferInstance

/-- Almost every sample under `nominalThetaPrior` lies in `nominalThetaBox` ($[0.1, 6]^4$). -/
theorem ae_mem_nominalThetaBox_nominalThetaPrior :
    ∀ᵐ θ ∂nominalThetaPrior, θ.ofLp ∈ nominalThetaBox := by
  have hcoord : IsProbabilityMeasure
      (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0.1 : ℝ) 6)) :=
    isProbabilityMeasure_cond_Icc_nominal
  let μCoord := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0.1 : ℝ) 6)
  let μPi : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ μCoord
  have hm : MeasurableSet {θ : EuclideanSpace ℝ (Fin 4) | θ.ofLp ∈ nominalThetaBox} :=
    appendixB_dataset_counts_and_box.2.2.preimage (WithLp.measurable_ofLp 2 (Fin 4 → ℝ))
  rw [nominalThetaPrior_def,
    ae_map_iff (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurable.aemeasurable hm]
  have hcoord_ae : ∀ r : Fin 4, ∀ᵐ v ∂μPi, v r ∈ Set.Icc (0.1 : ℝ) 6 := fun r ↦
    (measurePreserving_eval (fun _ : Fin 4 ↦ μCoord) r).quasiMeasurePreserving.ae
      (ProbabilityTheory.ae_cond_mem measurableSet_Icc)
  filter_upwards [ae_all_iff.mpr hcoord_ae] with v hv
  rw [nominalThetaBox_def, Set.mem_pi]
  intro r _
  rw [MeasurableEquiv.toLp_apply]
  exact hv r

/-- Strong measurability of `modelEvalLp (gbmAnoxicForward p A T) xs` with respect to
`nominalThetaPrior` whenever `0 < p.dN` and `0 < p.L`. -/
theorem aestronglyMeasurable_modelEvalLp_gbmAnoxicForward {p : GbmPdeParams}
    (hp_dN : 0 < p.dN) (hp_L : 0 < p.L) (A T : ℝ) {M : ℕ} (xs : Fin M → ℝ) :
    AEStronglyMeasurable (modelEvalLp (gbmAnoxicForward p A T) xs) nominalThetaPrior := by
  classical
  refine aestronglyMeasurable_modelEvalLp xs fun i ↦ ?_
  let S : Set (EuclideanSpace ℝ (Fin 4)) := {θ | θ.ofLp ∈ nominalThetaBox}
  have hS_meas : MeasurableSet S :=
    appendixB_dataset_counts_and_box.2.2.preimage (WithLp.measurable_ofLp 2 (Fin 4 → ℝ))
  have hS_cont : ContinuousOn (gbmAnoxicForward p A T (xs i)) S :=
    continuousOn_gbmAnoxicForward_nominalThetaBox hp_dN hp_L A T (xs i)
  have hm : Measurable (S.piecewise (gbmAnoxicForward p A T (xs i)) 0) :=
    hS_cont.measurable_piecewise continuous_zero.continuousOn hS_meas
  have hae : S.piecewise (gbmAnoxicForward p A T (xs i)) 0 =ᵐ[nominalThetaPrior]
      gbmAnoxicForward p A T (xs i) := by
    filter_upwards [ae_mem_nominalThetaBox_nominalThetaPrior] with θ hθ
    exact Set.piecewise_eq_of_mem S _ _ hθ
  exact ⟨_, hm, hae.symm⟩

end ForwardModelAndPrior

/-! ### 3. End-to-End Case-Study Synthesis Theorem -/

section CaseStudySynthesis

private lemma gbm_anoxic_chamber_fidelity (θ : EuclideanSpace ℝ (Fin 4))
    (hθ : θ.ofLp ∈ nominalThetaBox) :
    let p₀ := nominalChamberParams 0 refCalibrationTheta
    let η := gbmAnoxicForward p₀ (1 / 4) 1
    let θc := CalibrationTheta.equivLp.symm θ
    let pθ := p₀.withTheta θc
    let u := anoxicRobinLive pθ (1 / 4)
    let v := anoxicRobinDead pθ (1 / 4)
    let w := anoxicRobinOxygen pθ
    IsGoOrGrowSwitch (invThresholdGrowSwitch θc.b) (invThresholdGoSwitch θc.b) ∧
      IsOxygenConsumptionModeration (michaelisMenten pθ.km) ∧
      SolvesGbmPdeSystem pθ 1 u v w ∧
      ObeysGbmInitialCond pθ
        (fun x ↦ (1 / 4 : ℝ) * Real.cos (robinWaveNumber pθ.dN pθ.j pθ.L * (x - pθ.L / 2)))
        (fun _ ↦ 0) u v w ∧
      ObeysGbmBoundaryCond pθ 1 u w ∧
      (∀ x ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < u x t ∧ 0 ≤ v x t ∧ u x t + v x t < pθ.cSat) ∧
      (∀ x ∈ Icc (0 : ℝ) 2, ∀ t ∈ Ioc (0 : ℝ) 1, 0 < v x t ∧ u x t < u x t + v x t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..2, (deriv (u x) t + deriv (v x) t)) = -(u 0 t + u 2 t) / pθ.j +
          (1 / pθ.tauN) * ∫ x in (0 : ℝ)..2,
            growthSatFactor pθ.cSat (u x t) (v x t) *
              piecewiseGrowSwitch pθ.h1 (w x t) * u x t ∧
        -(u 0 t + u 2 t) / pθ.j < 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 2, η x θ = u x 1 ∧ 0 < η x θ) := by
  intro p₀ η θc pθ u v w
  rw [nominalThetaBox_def] at hθ
  have hcoord : ∀ r : Fin 4, 0 < θ r := fun r ↦
    lt_of_lt_of_le (by norm_num) (hθ r (Set.mem_univ r)).1
  have hθc_pos : θc.IsPositive := by
    dsimp only [θc]
    rw [CalibrationTheta.isPositive_iff, CalibrationTheta.equivLp_symm_apply]
    exact ⟨hcoord 0, hcoord 1, hcoord 2, hcoord 3⟩
  have hp₀ : p₀.IsPhysical := nominalChamberParams_isPhysical le_rfl refCalibrationTheta_isPositive
  have hpθ : pθ.IsPhysical := GbmPdeParams.withTheta_isPhysical hp₀ hθc_pos
  have hp₀_L : p₀.L = 2 := rfl
  have hp₀_cSat : p₀.cSat = 1 := rfl
  have hp₀_w0 : p₀.w0 = 0 := rfl
  have hpθ_L : pθ.L = 2 := by rw [GbmPdeParams.withTheta_L, hp₀_L]
  have hpθ_cSat : pθ.cSat = 1 := by rw [GbmPdeParams.withTheta_cSat, hp₀_cSat]
  have hpθ_w0 : pθ.w0 = 0 := by rw [GbmPdeParams.withTheta_w0, hp₀_w0]
  have hA : (1 / 4 : ℝ) ∈ Ioo 0 (pθ.cSat / 2) := by rw [hpθ_cSat]; norm_num
  obtain ⟨hsol, hic, hbc, hbdd, hout, hT⟩ :=
    anoxicRobinSolution_joint_spec hpθ hpθ_w0 zero_le_one hA
  refine ⟨isGoOrGrowSwitch_invThreshold hθc_pos.2.2.1,
    isOxygenConsumptionModeration_michaelisMenten hpθ.km_pos, hsol, hic, hbc,
    fun x hx t ht ↦ hbdd x (hpθ_L.symm ▸ hx) t ht, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hcos : 0 < Real.cos (robinWaveNumber pθ.dN pθ.j pθ.L * (x - pθ.L / 2)) :=
      cos_robinWaveNumber_pos hpθ.dN_pos hpθ.j_pos hpθ.L_pos (hpθ_L.symm ▸ hx)
    have hlam : 0 < anoxicDeathRate pθ := anoxicDeathRate_pos hpθ.tauD_pos hpθ.deltaH2_pos
    have hμ : 0 < anoxicDecayRate pθ := anoxicDecayRate_pos hpθ
    have hexp : Real.exp (-anoxicDecayRate pθ * t) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hμ) ht.1)
    have hv_pos : 0 < v x t := by
      dsimp only [v]
      rw [anoxicRobinDead_def]
      exact mul_pos (mul_pos (mul_pos (div_pos hlam hμ) (by norm_num)) (sub_pos.mpr hexp)) hcos
    exact ⟨hv_pos, lt_add_of_pos_right (u x t) hv_pos⟩
  · intro t ht
    set κ := robinWaveNumber pθ.dN pθ.j pθ.L
    have hflux_eq : (fun x' ↦ liveCellFlux pθ u w x' t) = fun x' ↦
        -pθ.dN * κ * (1 / 4 : ℝ) * Real.exp (-anoxicDecayRate pθ * t) *
          Real.sin (κ * (x' - pθ.L / 2)) := by
      ext x'
      rw [liveCellFlux_eq_fickian_of_oxygen_const pθ u (w0 := 0)
        (fun y ↦ anoxicRobinOxygen_def pθ y t)]
      have hu_d : HasDerivAt (fun y ↦ u y t)
          (-κ * (1 / 4 : ℝ) * Real.exp (-anoxicDecayRate pθ * t) *
            Real.sin (κ * (x' - pθ.L / 2))) x' := by
        have hu_fn : (fun y ↦ u y t) = fun y ↦
            ((1 / 4 : ℝ) * Real.exp (-anoxicDecayRate pθ * t)) *
              Real.cos (κ * (y - pθ.L / 2)) := by
          ext y
          rw [show u y t = anoxicRobinLive pθ (1 / 4) y t from rfl, anoxicRobinLive_def]
        rw [hu_fn]
        convert (((hasDerivAt_id' x').sub_const (pθ.L / 2)).const_mul κ).cos.const_mul
          ((1 / 4 : ℝ) * Real.exp (-anoxicDecayRate pθ * t)) using 1
        ring
      rw [hu_d.deriv]
      ring
    have hintFlux : IntervalIntegrable
        (fun x ↦ deriv (fun x' ↦ liveCellFlux pθ u w x' t) x) volume 0 pθ.L := by
      have hderiv_eq : (fun x ↦ deriv (fun x' ↦ liveCellFlux pθ u w x' t) x) = fun x ↦
          -pθ.dN * κ ^ 2 * (1 / 4 : ℝ) * Real.exp (-anoxicDecayRate pθ * t) *
            Real.cos (κ * (x - pθ.L / 2)) := by
        ext x
        rw [hflux_eq]
        have hd : HasDerivAt (fun x' ↦ -pθ.dN * κ * (1 / 4 : ℝ) *
            Real.exp (-anoxicDecayRate pθ * t) * Real.sin (κ * (x' - pθ.L / 2)))
            (-pθ.dN * κ ^ 2 * (1 / 4 : ℝ) * Real.exp (-anoxicDecayRate pθ * t) *
              Real.cos (κ * (x - pθ.L / 2))) x := by
          convert (((hasDerivAt_id' x).sub_const (pθ.L / 2)).const_mul κ).sin.const_mul
            (-pθ.dN * κ * (1 / 4 : ℝ) * Real.exp (-anoxicDecayRate pθ * t)) using 1
          ring
        exact hd.deriv
      rw [hderiv_eq]
      exact (Continuous.intervalIntegrable (by fun_prop) 0 pθ.L)
    have hintGrowth : IntervalIntegrable (fun x ↦ (1 / pθ.tauN) *
        growthSatFactor pθ.cSat (u x t) (v x t) * piecewiseGrowSwitch pθ.h1 (w x t) * u x t)
        volume 0 pθ.L := by
      have hzero : (fun x ↦ (1 / pθ.tauN) * growthSatFactor pθ.cSat (u x t) (v x t) *
          piecewiseGrowSwitch pθ.h1 (w x t) * u x t) = fun _ ↦ 0 := by
        ext x
        rw [show w x t = 0 from anoxicRobinOxygen_def pθ x t,
          piecewiseGrowSwitch_zero hpθ.h1_pos, mul_zero, zero_mul]
      rw [hzero]
      exact intervalIntegrable_const
    have hbal := chamber_cell_balance hsol hbc hpθ.L_pos.le hpθ.j_pos ht hintFlux hintGrowth
    rw [hpθ_L] at hbal
    exact ⟨hbal, hpθ_L ▸ hout t ht⟩
  · intro x hx
    exact ⟨by simp [η, gbmAnoxicForward_apply, u, pθ, θc],
      (hT x (hpθ_L.symm ▸ hx)).1⟩

private lemma gibbsPartition_biNegLogLik_gbm_pos (p₀ : GbmPdeParams) (hp₀_dN : 0 < p₀.dN)
    (hp₀_L : 0 < p₀.L) (A T : ℝ) {M : ℕ} (xs : Fin M → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    0 < gibbsPartition nominalThetaPrior
      (fun θ ↦ biNegLogLik (gbmAnoxicForward p₀ A T) xs z θ 1) := by
  have _ : IsProbabilityMeasure nominalThetaPrior := isProbabilityMeasure_nominalThetaPrior
  let η := gbmAnoxicForward p₀ A T
  have hμ : AEStronglyMeasurable (modelEvalLp η xs) nominalThetaPrior :=
    aestronglyMeasurable_modelEvalLp_gbmAnoxicForward hp₀_dN hp₀_L A T xs
  have hΦ_eq : (fun θ ↦ biNegLogLik η xs z θ 1) = fun θ ↦
      ((M : ℝ) * Real.log (2 * Real.pi * 1 ^ 2) + ‖z - modelEvalLp η xs θ‖ ^ 2 / 1 ^ 2) / 2 := by
    ext θ
    rw [biNegLogLik_eq_euclideanMismatchSq η xs z θ one_ne_zero, euclideanMismatchSq_def]
  have hcont : Continuous (fun m : EuclideanSpace ℝ (Fin M) ↦
      ((M : ℝ) * Real.log (2 * Real.pi * 1 ^ 2) + ‖z - m‖ ^ 2 / 1 ^ 2) / 2) := by
    fun_prop
  have hΦ_meas : AEStronglyMeasurable (fun θ ↦ biNegLogLik η xs z θ 1) nominalThetaPrior := by
    rw [hΦ_eq]
    exact hcont.comp_aestronglyMeasurable hμ
  have hΦ_bdd : ∀ᵐ θ ∂nominalThetaPrior,
      ((M : ℝ) * Real.log (2 * Real.pi * 1 ^ 2)) / 2 ≤ biNegLogLik η xs z θ 1 :=
    ae_of_all _ fun θ ↦ by
      rw [biNegLogLik_eq_euclideanMismatchSq η xs z θ one_ne_zero]
      linarith [euclideanMismatchSq_nonneg η xs z θ]
  have hL : Integrable (weightedGibbsLikelihood (fun _ ↦ 1) (fun θ ↦ biNegLogLik η xs z θ 1))
      nominalThetaPrior :=
    integrable_weightedGibbsLikelihood (integrable_const 1) hΦ_meas hΦ_bdd
  rw [gibbsPartition_def]
  exact weightedGibbsPartition_pos (ae_of_all _ fun _ ↦ zero_lt_one) hL

/-- **End-to-end case-study synthesis for `arXiv:2509.18998v1`**: connects constitutive biological
corrections (`ModelCorrections`), classical microfluidic anoxic GBM IBVP solvability and cell
balance across `[0.1, 6]^4` (`GoverningPDE`), stratified LHS surrogate interpolation, empirical
Bayes Gamma hyperpriors, Loewner covariance dominance, BI MAP–mismatch equivalence, and properness
of all four Bayesian Gibbs posteriors (`BI`, `BCE`, `BCD`, `BCED`) under `nominalThetaPrior` for the
genuine GBM forward operator `gbmAnoxicForward` (`CalibrationStrategies`), and continuous $L^2$
Kennedy–O'Hagan discrepancy cancellation on `[0, 2]` (`ErrorAndPosteriorStats`). -/
theorem gbm_caseStudy_end_to_end_synthesis :
    let p₀ : GbmPdeParams := nominalChamberParams 0 refCalibrationTheta
    let η : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := gbmAnoxicForward p₀ (1 / 4) 1
    let xs : Fin 2 → ℝ := ![0, 2]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let xSyn : Fin 2 → ℝ := fun i ↦
      lhsPoint (0 : ℝ) 2 (fun _ : Fin 1 ↦ Equiv.refl (Fin 2)) (fun _ _ ↦ (1 / 2 : ℝ)) i 0
    let θSyn : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      lhsPoint (0.1 : ℝ) 6 (fun _ : Fin 4 ↦ Equiv.refl (Fin 2)) (fun _ _ ↦ (1 / 2 : ℝ))
    let pSyn : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 4) := fun i ↦ (xSyn i, θSyn i)
    let ySyn : Fin 2 → ℝ := fun i ↦ η (xSyn i) (θSyn i)
    let hs : BceHyperparams := ⟨1, 1, 1⟩
    let hd : BcdHyperparams := ⟨1, 1⟩
    (∀ θ : EuclideanSpace ℝ (Fin 4), θ.ofLp ∈ nominalThetaBox →
      let θc := CalibrationTheta.equivLp.symm θ
      let pθ := p₀.withTheta θc
      let u := anoxicRobinLive pθ (1 / 4)
      let v := anoxicRobinDead pθ (1 / 4)
      let w := anoxicRobinOxygen pθ
      IsGoOrGrowSwitch (invThresholdGrowSwitch θc.b) (invThresholdGoSwitch θc.b) ∧
        IsOxygenConsumptionModeration (michaelisMenten pθ.km) ∧
        SolvesGbmPdeSystem pθ 1 u v w ∧
        ObeysGbmInitialCond pθ
          (fun x ↦ (1 / 4 : ℝ) * Real.cos (robinWaveNumber pθ.dN pθ.j pθ.L * (x - pθ.L / 2)))
          (fun _ ↦ 0) u v w ∧
        ObeysGbmBoundaryCond pθ 1 u w ∧
        (∀ x ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 1,
          0 < u x t ∧ 0 ≤ v x t ∧ u x t + v x t < pθ.cSat) ∧
        (∀ x ∈ Icc (0 : ℝ) 2, ∀ t ∈ Ioc (0 : ℝ) 1, 0 < v x t ∧ u x t < u x t + v x t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          (∫ x in (0 : ℝ)..2, (deriv (u x) t + deriv (v x) t)) = -(u 0 t + u 2 t) / pθ.j +
            (1 / pθ.tauN) * ∫ x in (0 : ℝ)..2,
              growthSatFactor pθ.cSat (u x t) (v x t) *
                piecewiseGrowSwitch pθ.h1 (w x t) * u x t ∧
          -(u 0 t + u 2 t) / pθ.j < 0) ∧
        (∀ x ∈ Icc (0 : ℝ) 2, η x θ = u x 1 ∧ 0 < η x θ)) ∧
    (Function.Injective pSyn ∧
      (∀ i, xSyn i ∈ Icc (0 : ℝ) 2 ∧ (θSyn i).ofLp ∈ nominalThetaBox) ∧
      (∀ r : Fin 4, ∀ k : Fin 2, ∃! i : Fin 2, θSyn i r ∈ lhsStratum 0.1 6 k) ∧
      (bceTrainGram pSyn hs).PosDef ∧
      ((fun i : Fin 2 ↦ bceSurrogateMean xSyn pSyn ySyn hs (θSyn i) i) = ySyn) ∧
      IsProbabilityMeasure nominalThetaPrior ∧
      IsProbabilityMeasure (lengthScalePrior (avgPairwiseDist xs)) ∧
      IsProbabilityMeasure (signalVarPrior 1) ∧
      IsProbabilityMeasure (obsNoiseStdPrior (meanAbsAmplitude z.ofLp)) ∧
      (biCov 2 1).PosDef ∧ (bcdCov xs hd 1).PosDef ∧
      (∀ θ : EuclideanSpace ℝ (Fin 4),
        (bceCov xs pSyn hs θ 1).PosDef ∧ (bcedCov xs pSyn hs hd θ 1).PosDef ∧
        ((biCov 2 1 ≤ bceCov xs pSyn hs θ 1 ∧
          bceCov xs pSyn hs θ 1 ≤ bcedCov xs pSyn hs hd θ 1) ∧
         (biCov 2 1 ≤ bcdCov xs hd 1 ∧
          bcdCov xs hd 1 ≤ bcedCov xs pSyn hs hd θ 1))) ∧
      biCov 2 1 ≠ bcdCov xs hd 1 ∧
      (∀ θ₀ : EuclideanSpace ℝ (Fin 4),
        IsMaxOn (gibbsDensity nominalThetaPrior (fun θ ↦ biNegLogLik η xs z θ 1))
          {θ : EuclideanSpace ℝ (Fin 4) | θ.ofLp ∈ nominalThetaBox} θ₀ ↔
          IsMinOn (euclideanMismatchSq η xs z)
            {θ : EuclideanSpace ℝ (Fin 4) | θ.ofLp ∈ nominalThetaBox} θ₀) ∧
      IsProbabilityMeasure (gibbsPosterior nominalThetaPrior (fun θ ↦ biNegLogLik η xs z θ 1)) ∧
      IsProbabilityMeasure
        (gibbsPosterior nominalThetaPrior (fun θ ↦ bceNegLogLik xs pSyn ySyn z hs θ 1)) ∧
      IsProbabilityMeasure
        (gibbsPosterior nominalThetaPrior (fun θ ↦ bcdNegLogLik η xs z θ hd 1)) ∧
      IsProbabilityMeasure
        (gibbsPosterior nominalThetaPrior (fun θ ↦ bcedNegLogLik xs pSyn ySyn z hs hd θ 1))) ∧
    (∀ (θHat : EuclideanSpace ℝ (Fin 4)) (δ ε zProf : ℝ → ℝ),
      ContinuousOn δ (Icc 0 2) → ContinuousOn ε (Icc 0 2) →
      (∀ x, zProf x = η x θHat + δ x + ε x) →
      ContinuousOn (fun x ↦ η x θHat) (Icc 0 2) ∧
        ContinuousOn (fun x ↦ η x θHat + δ x) (Icc 0 2) ∧
        ContinuousOn zProf (Icc 0 2) ∧
        (∀ x, calibrationDeviation zProf η θHat x = δ x + ε x) ∧
        profileRelL2Error p₀.cSat 2 (fun x ↦ η x θHat) zProf =
          profileRelL2Error p₀.cSat 2 (fun x ↦ δ x + ε x) 0 ∧
        profileRelL2Error p₀.cSat 2 (fun x ↦ η x θHat + δ x) zProf =
          profileRelL2Error p₀.cSat 2 ε 0 ∧
        (profileRelL2Error p₀.cSat 2 (fun x ↦ η x θHat + δ x) zProf = 0 ↔
          ∀ x ∈ Icc (0 : ℝ) 2, ε x = 0)) := by
  intro p₀ η xs z xSyn θSyn pSyn ySyn hs hd
  have hp₀ : p₀.IsPhysical := nominalChamberParams_isPhysical le_rfl refCalibrationTheta_isPositive
  have hp₀_cSat : p₀.cSat = 1 := rfl
  have hu : ∀ (i : Fin 2) (r : Fin 4), (0 : ℝ) ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hθ_inj : Function.Injective θSyn := lhsPoint_injective (by norm_num : (0.1 : ℝ) < 6) _ hu
  have hp_inj : Function.Injective pSyn := fun i j hij ↦ hθ_inj (congrArg Prod.snd hij)
  have hd_val : avgPairwiseDist xs = 2 := by
    rw [avgPairwiseDist_fin_two]
    norm_num [xs, Real.dist_eq]
  have hy_val : meanAbsAmplitude z.ofLp = (3 / 2 : ℝ) := by
    rw [meanAbsAmplitude_def, Fin.sum_univ_two]
    norm_num [z]
  have hpriors := appendixB_hyperpriors_moments (d := avgPairwiseDist xs) (sY := 1)
    (yBar := meanAbsAmplitude z.ofLp) (by rw [hd_val]; norm_num) one_pos (by rw [hy_val]; norm_num)
  have hne : biCov 2 1 ≠ bcdCov xs hd 1 := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [biCov_apply, bcdCov_apply, Matrix.one_apply_eq, squaredExpKernel_self] at h00
    norm_num [hd] at h00
  have hprior_prob : IsProbabilityMeasure nominalThetaPrior :=
    isProbabilityMeasure_nominalThetaPrior
  have hμ_meas : AEStronglyMeasurable (modelEvalLp η xs) nominalThetaPrior :=
    aestronglyMeasurable_modelEvalLp_gbmAnoxicForward hp₀.dN_pos hp₀.L_pos (1 / 4) 1 xs
  have hZ_pos : 0 < gibbsPartition nominalThetaPrior (fun θ ↦ biNegLogLik η xs z θ 1) :=
    gibbsPartition_biNegLogLik_gbm_pos p₀ hp₀.dN_pos hp₀.L_pos (1 / 4) 1 xs z
  refine ⟨gbm_anoxic_chamber_fidelity, ⟨hp_inj, fun i ↦ ?_, fun r k ↦ ?_, ?_, ?_,
    hprior_prob, hpriors.1, hpriors.2.2.2.1, hpriors.2.2.2.2.2.2.1,
    posDef_biCov 2 one_ne_zero, posDef_bcdCov xs zero_le_one one_ne_zero one_ne_zero,
    fun θ ↦ ?_, hne, fun θ₀ ↦ ?_,
    isProbabilityMeasure_biPosterior_fixedSigma η xs z 1 hμ_meas,
    isProbabilityMeasure_bcePosterior_fixed xs hp_inj ySyn z
      one_pos one_ne_zero one_ne_zero one_ne_zero,
    isProbabilityMeasure_bcdPosterior_fixed η xs z zero_le_one one_ne_zero 1 hμ_meas,
    isProbabilityMeasure_bcedPosterior_fixed xs hp_inj ySyn z
      one_pos one_ne_zero one_ne_zero zero_le_one one_ne_zero one_ne_zero⟩, ?_⟩
  · exact ⟨lhsPoint_mem_Icc (by norm_num) _ (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) i 0,
      lhsPoint_mem_nominalThetaBox _ (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) i⟩
  · exact (lhsPoint_marginal_stratification (by norm_num : (0.1 : ℝ) < 6) _ hu r k).1
  · exact (posDef_bceTrainGram hp_inj one_pos one_ne_zero one_ne_zero).1
  · ext i
    exact bceSurrogateMean_interpolates hp_inj ySyn one_pos one_ne_zero one_ne_zero rfl
  · exact ⟨posDef_bceCov xs hp_inj one_pos one_ne_zero one_ne_zero θ one_ne_zero,
      posDef_bcedCov xs hp_inj one_pos one_ne_zero one_ne_zero zero_le_one one_ne_zero θ
        one_ne_zero,
      strategy_cov_loewner_diamond xs hp_inj (hs := hs) one_pos one_ne_zero one_ne_zero
        (hd := hd) zero_le_one one_ne_zero θ 1⟩
  · exact isMaxOn_biGibbsDensity_iff_isMinOn_euclideanMismatchSq η xs z one_ne_zero hZ_pos
      {θ : EuclideanSpace ℝ (Fin 4) | θ.ofLp ∈ nominalThetaBox} θ₀
  · intro θHat δ ε zProf hδ hε hz
    have hη_cont : ContinuousOn (fun x ↦ η x θHat) (Icc 0 2) :=
      (continuous_gbmAnoxicForward_space p₀ (1 / 4) 1 θHat).continuousOn
    have hz_eq : zProf = fun x ↦ η x θHat + δ x + ε x := funext hz
    have hk_sub : ∀ x ∈ Icc (0 : ℝ) 2, zProf x = η x θHat + δ x + ε x := fun x _ ↦ hz x
    have hwith := profileRelL2Error_of_koh_with_discrepancy (cSat := p₀.cSat)
      (by norm_num : (0 : ℝ) ≤ 2) hk_sub
    refine ⟨hη_cont, hη_cont.add hδ, ?_, fun x ↦ calibrationDeviation_eq_add_of_koh (hz x),
      profileRelL2Error_of_koh_without_discrepancy (by norm_num : (0 : ℝ) ≤ 2) hk_sub,
      hwith, ?_⟩
    · rw [hz_eq]
      exact (hη_cont.add hδ).add hε
    · rw [hwith]
      simpa using profileRelL2Error_eq_zero_iff (hp₀_cSat ▸ zero_lt_one) (by norm_num : (0 : ℝ) < 2)
        hε (continuous_zero : Continuous (0 : ℝ → ℝ)).continuousOn

end CaseStudySynthesis

end Papers.arxiv_2509_18998
