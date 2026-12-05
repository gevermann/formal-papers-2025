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

public import PaperLib.MeasureTheory.OptimalTransport.BoundedEmpiricalRate
public import PaperLib.Optimization.VariationalAnalysis.DistributionallyRobustStability
public import Papers.arxiv_2505_13499.Defs
public import Papers.arxiv_2505_13499.ForwardStability
public import Papers.arxiv_2505_13499.WellPosednessAndCharacteristics
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Tactic

/-!
# Perturbation Robustness, OOD Generalization, and High-Probability Sample Complexity

This module formalizes Appendices H.2–H.4 of `arXiv:2505.13499v1` under standard Lean axioms,
together with a joint intended-domain non-vacuity check across the full OT-Transformer pipeline:

1. **Robustness under sampling error or data perturbation (`eq:stability_data_error`)**:
   triangle-inequality bounds for $W_p(\mathbf{T}_\#\nu, \tilde{\nu})$ in terms of the input
   distribution gap, training discrepancy $W_p(\mathbf{T}_\#\mu, \tilde{\mu})$, and output
   distribution gap, plus vanishing training discrepancy at zero MSE training loss.
2. **McShane–Whitney Lipschitz extension and bounded-domain loss regularity**: subtype-indexed
   McShane–Whitney extension preserving `LipschitzWith` constants on arbitrary nonempty subsets,
   and `LipschitzOnWith` bounds for both `mseLoss` and `crossEntropyLoss` over bounded input
   domains.
3. **Deterministic out-of-distribution generalization (`eq:generalization:1`,
   `eq:deterministic_generalization`)**: Kantorovich-ball bounds via weak duality on bounded domains
   for abstract, regression, and classification OT-Transformers.
4. **Empirical sample complexity and high-probability generalization (`eq:sample_complexity`)**:
   explicit two-point counterexample refuting the paper's unscaled fluctuation term
   $\sqrt{\log(1/\delta)/N}$ for every dimension $d \ge 1$ and constant $C > 0$, together with the
   repaired diameter-scaled high-probability generalization bounds using `fournierGuillinRadius`.
5. **Joint intended-domain witness**: multi-token, multi-class ($d = 2, n = 2, c = 2$) witness
   jointly satisfying open-loop well-posedness, non-intersecting HJB trajectories, forward
   stability, $W_2$ pushforward robustness, and the high-probability generalization bound.

## Source correspondence

- `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`):
  Appendix H.2, Appendix H.3, and Appendix H.4.

## Formalization Notes

- Appendix H.4: the paper's sample complexity display omits the
  domain diameter factor $D$ in the concentration fluctuation term $\sqrt{\log(1/\delta)/N}$ (and
  states $N^{-1/d}$ uniformly without the $d = 1, 2$ cases).
  `exists_counterexample_eq_sample_complexity_unscaled` refutes the unscaled formula for every
  $d \ge 1$ and $C > 0$, and `fournierGuillinRadius` / `generalization_bound_high_prob_*`
  formalize the repaired diameter-scaled bounds. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_13499

open Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Robustness Under Sampling Error and Data Perturbation (Appendix H.2) -/

section DataPerturbation

/-- Triangle-inequality bound in `ℝ≥0∞`: if pushforward along
`T_map` is `C_tilde`-Lipschitz in `W_p`, then `W_p(ν.map T_map, nuTilde)` is bounded by
`ENNReal.ofReal C_tilde * W_p(μ, ν) + W_p(μ.map T_map, muTilde) + W_p(muTilde, nuTilde)`. -/
theorem wassersteinEDist_map_perturbation_le {E F : Type*} [MeasurableSpace E] [EDist E]
    [MeasurableSpace F] [PseudoEMetricSpace F] [StandardBorelSpace F]
    (hdF : Measurable fun z : F × F ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (C_tilde : ℝ) (T_map : E → F) (hT_meas : Measurable T_map)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (muTilde nuTilde : Measure F) [IsProbabilityMeasure muTilde]
    (hstab : TauCeti.wassersteinEDist p (μ.map T_map) (ν.map T_map) ≤
      ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν) :
    TauCeti.wassersteinEDist p (ν.map T_map) nuTilde ≤
      ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν +
        TauCeti.wassersteinEDist p (μ.map T_map) muTilde +
        TauCeti.wassersteinEDist p muTilde nuTilde := by
  have : IsProbabilityMeasure (μ.map T_map) := Measure.isProbabilityMeasure_map_iff
    hT_meas.aemeasurable |>.mpr inferInstance
  have : IsProbabilityMeasure (ν.map T_map) := Measure.isProbabilityMeasure_map_iff
    hT_meas.aemeasurable |>.mpr inferInstance
  calc
    TauCeti.wassersteinEDist p (ν.map T_map) nuTilde
      ≤ TauCeti.wassersteinEDist p (ν.map T_map) (μ.map T_map) +
          TauCeti.wassersteinEDist p (μ.map T_map) nuTilde :=
          TauCeti.wassersteinEDist_triangle hdF hp (ν.map T_map) (μ.map T_map) nuTilde
    _ ≤ TauCeti.wassersteinEDist p (μ.map T_map) (ν.map T_map) +
          (TauCeti.wassersteinEDist p (μ.map T_map) muTilde +
            TauCeti.wassersteinEDist p muTilde nuTilde) := by
          rw [TauCeti.wassersteinEDist_comm hdF]
          exact add_le_add le_rfl
            (TauCeti.wassersteinEDist_triangle hdF hp (μ.map T_map) muTilde nuTilde)
    _ ≤ ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν +
          (TauCeti.wassersteinEDist p (μ.map T_map) muTilde +
            TauCeti.wassersteinEDist p muTilde nuTilde) := add_le_add hstab le_rfl
    _ = ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν +
          TauCeti.wassersteinEDist p (μ.map T_map) muTilde +
          TauCeti.wassersteinEDist p muTilde nuTilde := by rw [add_assoc]

/-- Real-valued (`toReal`) form of `wassersteinEDist_map_perturbation_le` under finiteness of all
three right-hand-side Wasserstein distances and nonnegativity of `C_tilde`. -/
theorem toReal_wassersteinEDist_map_perturbation_le {E F : Type*} [MeasurableSpace E] [EDist E]
    [MeasurableSpace F] [PseudoEMetricSpace F] [StandardBorelSpace F]
    (hdF : Measurable fun z : F × F ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C_tilde : ℝ} (hC : 0 ≤ C_tilde) (T_map : E → F)
    (hT_meas : Measurable T_map) (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (muTilde nuTilde : Measure F) [IsProbabilityMeasure muTilde]
    (hstab : TauCeti.wassersteinEDist p (μ.map T_map) (ν.map T_map) ≤
      ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν)
    (hW1 : TauCeti.wassersteinEDist p μ ν ≠ ⊤)
    (hW2 : TauCeti.wassersteinEDist p (μ.map T_map) muTilde ≠ ⊤)
    (hW3 : TauCeti.wassersteinEDist p muTilde nuTilde ≠ ⊤) :
    (TauCeti.wassersteinEDist p (ν.map T_map) nuTilde).toReal ≤
      C_tilde * (TauCeti.wassersteinEDist p μ ν).toReal +
        (TauCeti.wassersteinEDist p (μ.map T_map) muTilde).toReal +
        (TauCeti.wassersteinEDist p muTilde nuTilde).toReal := by
  have hle := wassersteinEDist_map_perturbation_le hdF hp C_tilde T_map hT_meas μ ν muTilde
    nuTilde hstab
  have hfin1 : ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW1
  have hfin : ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν +
      TauCeti.wassersteinEDist p (μ.map T_map) muTilde +
      TauCeti.wassersteinEDist p muTilde nuTilde ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hW2⟩, hW3⟩
  have hto := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hW2⟩) hW3,
    ENNReal.toReal_add hfin1 hW2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hto

/-- Appendix H.2, abstract Euclidean $L^2$ formulation for
every $p \in [1, \infty]$. -/
theorem thm_stability_data_error_l2_abstract {m c : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (G : EuclideanSpace ℝ (Fin m) → Y → ℝ)
    (g_o : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c))
    (lam T L : ℝ) (y : Y) (hL : 0 ≤ L) (hT : 0 ≤ T) (hlam : T * L ^ 2 < lam)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hgrad_x : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun W ↦ G W y) Z₁ - gradient (fun W ↦ G W y) Z₂‖ ≤ L ^ 2 * ‖Z₁ - Z₂‖)
    (hg_o : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m), ‖g_o Z₁ - g_o Z₂‖ ≤ L * ‖Z₁ - Z₂‖)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (muTilde nuTilde : Measure (EuclideanSpace ℝ (Fin c))) [IsProbabilityMeasure muTilde] :
    let T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c) :=
      fun x ↦ g_o (otTerminalVec G lam T y x)
    TauCeti.wassersteinEDist p (ν.map T_vec) nuTilde ≤
      ENNReal.ofReal ((1 - T * L ^ 2 / lam)⁻¹ * L) * TauCeti.wassersteinEDist p μ ν +
        TauCeti.wassersteinEDist p (μ.map T_vec) muTilde +
        TauCeti.wassersteinEDist p muTilde nuTilde := by
  intro T_vec
  have hT_cont : Continuous T_vec := by
    let K := Real.toNNReal ((1 - T * L ^ 2 / lam)⁻¹ * L)
    have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hT (pow_nonneg hL 2)) hlam
    have hK_nonneg : 0 ≤ (1 - T * L ^ 2 / lam)⁻¹ * L := mul_nonneg (inv_nonneg.mpr
      (sub_nonneg.mpr ((div_lt_one hlam_pos).mpr hlam).le)) hL
    refine (LipschitzWith.of_dist_le_mul (K := K) fun x₁ x₂ ↦ ?_).continuous
    rw [Real.coe_toNNReal _ hK_nonneg, dist_eq_norm, dist_eq_norm]
    simpa [T_vec, otTerminalVec_apply, mul_assoc] using stable_forward_abstract G g_o lam T L y y
      x₁ x₂ hL hT hlam hG_conv hG_c1 hG_conv hG_c1 hgrad_x (fun _ ↦ by simp) hg_o
  exact wassersteinEDist_map_perturbation_le measurable_edist hp _ T_vec hT_cont.measurable μ ν
    muTilde nuTilde
    (thm_wasserstein_stab_l2_abstract G g_o lam T L y hL hT hlam hG_conv hG_c1 hgrad_x hg_o p μ ν)

/-- Appendix H.2, Euclidean $L^2$ regression OT-Transformer
perturbation bound for every $p \in [1, \infty]$. -/
theorem thm_stability_data_error_l2_regression {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} (y : EuclideanSpace ℝ (Fin c)) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (muTilde nuTilde : Measure (EuclideanSpace ℝ (Fin c))) [IsProbabilityMeasure muTilde] :
    let L := outputOpNorm ψ_o
    let T_vec := otRegressionOutputVec ψ_o lam T y
    TauCeti.wassersteinEDist p (ν.map T_vec) nuTilde ≤
      ENNReal.ofReal ((1 - T * L ^ 2 / lam)⁻¹ * L) * TauCeti.wassersteinEDist p μ ν +
        TauCeti.wassersteinEDist p (μ.map T_vec) muTilde +
        TauCeti.wassersteinEDist p muTilde nuTilde :=
  wassersteinEDist_map_perturbation_le measurable_edist hp _ _
    (lipschitzWith_otRegressionOutputVec ψ_o y hT hlam).continuous.measurable μ ν muTilde nuTilde
    (thm_wasserstein_stab_l2_regression ψ_o y hT hlam p μ ν)

/-- Appendix H.2, Euclidean $L^2$ classification OT-Transformer
perturbation bound for every $p \in [1, \infty]$ and $y \in \Delta^{c-1}$. -/
theorem thm_stability_data_error_l2_classification {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} {y : EuclideanSpace ℝ (Fin c)} (hy : IsProbSimplexVec y) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (muTilde nuTilde : Measure (EuclideanSpace ℝ (Fin c))) [IsProbabilityMeasure muTilde] :
    let L := outputOpNorm ψ_o
    let T_vec := otClassificationOutputVec ψ_o lam T y
    TauCeti.wassersteinEDist p (ν.map T_vec) nuTilde ≤
      ENNReal.ofReal ((1 - T * L ^ 2 / lam)⁻¹ * L) * TauCeti.wassersteinEDist p μ ν +
        TauCeti.wassersteinEDist p (μ.map T_vec) muTilde +
        TauCeti.wassersteinEDist p muTilde nuTilde :=
  wassersteinEDist_map_perturbation_le measurable_edist hp _ _
    (lipschitzWith_otClassificationOutputVec ψ_o hy hT hlam).continuous.measurable μ ν muTilde
    nuTilde (thm_wasserstein_stab_l2_classification ψ_o hy hT hlam p μ ν)

/-- Appendix H.2, $\ell^p$ (`PiLp`) regression perturbation
bound for every $p \ge 1$. -/
theorem thm_stability_data_error_lp_regression {d n c : ℕ}
    (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ) (lam T : ℝ) (y : EuclideanSpace ℝ (Fin c))
    (hT : 0 ≤ T) (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ∃ Chat > 0,
      ∀ (μ ν : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (muTilde nuTilde : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ)))
        [IsProbabilityMeasure muTilde],
        let L := outputOpNorm ψ_o
        let T_p : PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ) →
            PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
          fun x ↦ WithLp.toLp (ENNReal.ofReal p)
            (otRegressionOutputVec ψ_o lam T y (WithLp.toLp 2 x.ofLp)).ofLp
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (ν.map T_p) nuTilde ≤
          ENNReal.ofReal (Chat * L * (1 - T * L ^ 2 / lam)⁻¹) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν +
            TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map T_p) muTilde +
            TauCeti.wassersteinEDist (ENNReal.ofReal p) muTilde nuTilde := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨Chat, hChat_pos, hChat⟩ :=
    thm_wasserstein_stab_lp_regression ψ_o lam T y hT hlam p hp
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hT_meas : Measurable (fun x : PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ) ↦
      WithLp.toLp (ENNReal.ofReal p)
        (otRegressionOutputVec ψ_o lam T y (WithLp.toLp 2 x.ofLp)).ofLp) :=
    (WithLp.measurable_toLp _ _).comp ((WithLp.measurable_ofLp _ _).comp
      ((lipschitzWith_otRegressionOutputVec ψ_o y hT hlam).continuous.measurable.comp
        ((WithLp.measurable_toLp _ _).comp (WithLp.measurable_ofLp _ _))))
  exact ⟨Chat, hChat_pos, fun μ ν _ _ muTilde nuTilde _ ↦
    wassersteinEDist_map_perturbation_le measurable_edist hp_enn _ _ hT_meas μ ν muTilde nuTilde
      (hChat μ ν)⟩

/-- Appendix H.2, $\ell^p$ (`PiLp`) classification perturbation
bound for every $p \ge 1$ and $y \in \Delta^{c-1}$. -/
theorem thm_stability_data_error_lp_classification {d n c : ℕ}
    (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ) (lam T : ℝ) {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) (hT : 0 ≤ T) (hlam : T * outputOpNorm ψ_o ^ 2 < lam)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ Chat > 0,
      ∀ (μ ν : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (muTilde nuTilde : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ)))
        [IsProbabilityMeasure muTilde],
        let L := outputOpNorm ψ_o
        let T_p : PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ) →
            PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
          fun x ↦ WithLp.toLp (ENNReal.ofReal p)
            (otClassificationOutputVec ψ_o lam T y (WithLp.toLp 2 x.ofLp)).ofLp
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (ν.map T_p) nuTilde ≤
          ENNReal.ofReal (Chat * L * (1 - T * L ^ 2 / lam)⁻¹) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν +
            TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map T_p) muTilde +
            TauCeti.wassersteinEDist (ENNReal.ofReal p) muTilde nuTilde := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨Chat, hChat_pos, hChat⟩ :=
    thm_wasserstein_stab_lp_classification ψ_o lam T hy hT hlam p hp
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hT_meas : Measurable (fun x : PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ) ↦
      WithLp.toLp (ENNReal.ofReal p)
        (otClassificationOutputVec ψ_o lam T y (WithLp.toLp 2 x.ofLp)).ofLp) :=
    (WithLp.measurable_toLp _ _).comp ((WithLp.measurable_ofLp _ _).comp
      ((lipschitzWith_otClassificationOutputVec ψ_o hy hT hlam).continuous.measurable.comp
        ((WithLp.measurable_toLp _ _).comp (WithLp.measurable_ofLp _ _))))
  exact ⟨Chat, hChat_pos, fun μ ν _ _ muTilde nuTilde _ ↦
    wassersteinEDist_map_perturbation_le measurable_edist hp_enn _ _ hT_meas μ ν muTilde nuTilde
      (hChat μ ν)⟩

/-- Zero-training-discrepancy specialization of Appendix H.2: when $\mathbf{T}_\#\mu = \tilde{\mu}$,
the middle term $W_p(\mathbf{T}_\#\mu, \tilde{\mu})$ vanishes. -/
theorem thm_stability_data_error_of_map_eq {E F : Type*} [MeasurableSpace E] [EDist E]
    [MeasurableSpace F] [PseudoEMetricSpace F] [StandardBorelSpace F]
    (hdF : Measurable fun z : F × F ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (C_tilde : ℝ) (T_map : E → F) (hT_meas : Measurable T_map)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (muTilde nuTilde : Measure F) [IsProbabilityMeasure muTilde]
    (hmatch : μ.map T_map = muTilde)
    (hstab : TauCeti.wassersteinEDist p (μ.map T_map) (ν.map T_map) ≤
      ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν) :
    TauCeti.wassersteinEDist p (ν.map T_map) nuTilde ≤
      ENNReal.ofReal C_tilde * TauCeti.wassersteinEDist p μ ν +
        TauCeti.wassersteinEDist p muTilde nuTilde := by
  have h := wassersteinEDist_map_perturbation_le hdF hp C_tilde T_map hT_meas μ ν muTilde
    nuTilde hstab
  rwa [hmatch, TauCeti.wassersteinEDist_self_of_measurable_edist hdF, add_zero] at h

/-- Zero expected MSE training loss on a joint training distribution $\rho$ implies
$\rho_1.\mathrm{map}\;T_{\mathrm{map}} = \rho_2$ and hence vanishing output distribution discrepancy
$W_p(\mathbf{T}_\#\mu, \tilde{\mu}) = 0$ (Appendix H.2). -/
theorem wassersteinEDist_map_eq_zero_of_zero_mse_loss {E : Type*} {c : ℕ} [MeasurableSpace E]
    (T_map : E → EuclideanSpace ℝ (Fin c)) (hT_meas : Measurable T_map)
    (ρ : Measure (E × EuclideanSpace ℝ (Fin c)))
    (hint : Integrable (fun z : E × EuclideanSpace ℝ (Fin c) ↦ mseLoss (T_map z.1) z.2) ρ)
    (hzero : ∫ z : E × EuclideanSpace ℝ (Fin c), mseLoss (T_map z.1) z.2 ∂ρ = 0) (p : ℝ≥0∞) :
    ρ.fst.map T_map = ρ.snd ∧ TauCeti.wassersteinEDist p (ρ.fst.map T_map) ρ.snd = 0 := by
  have hae : (fun z : E × EuclideanSpace ℝ (Fin c) ↦ mseLoss (T_map z.1) z.2) =ᵐ[ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun z ↦ by
      rw [mseLoss_def]; positivity) hint).mp hzero
  have heq_ae : (fun z : E × EuclideanSpace ℝ (Fin c) ↦ T_map z.1) =ᵐ[ρ] Prod.snd := by
    filter_upwards [hae] with z hz
    simp only [Pi.zero_apply, mseLoss_def, one_div, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero,
      ne_eq, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, sub_eq_zero, false_or] at hz
    exact hz
  have hmap : ρ.fst.map T_map = ρ.snd := by
    rw [Measure.fst, Measure.snd, Measure.map_map hT_meas measurable_fst]
    exact Measure.map_congr heq_ae
  exact ⟨hmap, hmap ▸ TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist p ρ.snd⟩

end DataPerturbation

/-! ### 2. McShane–Whitney Lipschitz Extension and Bounded-Domain Loss Regularity -/

section McShaneAndLossLipschitz

/-- Subtype-indexed McShane–Whitney Lipschitz extension of `g : F → ℝ` from `Z : Set F` to all of
`F`: `⨅ w : Z, g w + (K : ℝ) * dist z w`. -/
def mcShaneExtension {F : Type*} [PseudoMetricSpace F] (K : ℝ≥0) (g : F → ℝ) (Z : Set F)
    (z : F) : ℝ :=
  ⨅ w : Z, g w.1 + (K : ℝ) * dist z w.1

theorem mcShaneExtension_def {F : Type*} [PseudoMetricSpace F] (K : ℝ≥0) (g : F → ℝ)
    (Z : Set F) (z : F) :
    mcShaneExtension K g Z z = ⨅ w : Z, g w.1 + (K : ℝ) * dist z w.1 := by
  rfl

private lemma mcShaneExtension_bddBelow {F : Type*} [PseudoMetricSpace F] {K : ℝ≥0} {g : F → ℝ}
    {Z : Set F} (hZ : Z.Nonempty) (hg : LipschitzOnWith K g Z) (z : F) :
    BddBelow (Set.range fun w : Z ↦ g w.1 + (K : ℝ) * dist z w.1) := by
  obtain ⟨w₀, hw₀⟩ := hZ
  refine ⟨g w₀ - (K : ℝ) * dist w₀ z, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hg) w₀ hw₀ w.1 w.2
  rw [Real.dist_eq] at hlip
  have h1 : g w₀ - g w.1 ≤ (K : ℝ) * dist w₀ w.1 := (le_abs_self _).trans hlip
  have h2 : (K : ℝ) * dist w₀ w.1 ≤ (K : ℝ) * (dist w₀ z + dist z w.1) :=
    mul_le_mul_of_nonneg_left (dist_triangle w₀ z w.1) K.coe_nonneg
  linarith

/-- Global `K`-Lipschitzness of `mcShaneExtension K g Z` whenever `Z` is nonempty and `g` is
`LipschitzOnWith K` on `Z`. -/
theorem lipschitzWith_mcShaneExtension {F : Type*} [PseudoMetricSpace F] {K : ℝ≥0} {g : F → ℝ}
    {Z : Set F} (hZ : Z.Nonempty) (hg : LipschitzOnWith K g Z) :
    LipschitzWith K (mcShaneExtension K g Z) := by
  have : Nonempty Z := hZ.to_subtype
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have hdir (a b : F) : mcShaneExtension K g Z a - mcShaneExtension K g Z b ≤
      (K : ℝ) * dist a b := by
    have hinf : mcShaneExtension K g Z a - (K : ℝ) * dist a b ≤ mcShaneExtension K g Z b := by
      rw [mcShaneExtension_def (z := b)]
      refine le_ciInf fun w ↦ ?_
      have hle : mcShaneExtension K g Z a ≤ g w.1 + (K : ℝ) * dist a w.1 :=
        ciInf_le (mcShaneExtension_bddBelow hZ hg a) w
      have htri : (K : ℝ) * dist a w.1 ≤ (K : ℝ) * (dist b w.1 + dist a b) :=
        mul_le_mul_of_nonneg_left (by rw [add_comm]; exact dist_triangle a b w.1) K.coe_nonneg
      linarith
    linarith
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hdir z₁ z₂, by rw [dist_comm z₁ z₂]; exact hdir z₂ z₁⟩

/-- `mcShaneExtension K g Z` agrees with `g` on `Z` whenever `g` is `LipschitzOnWith K` on `Z`. -/
theorem mcShaneExtension_eqOn {F : Type*} [PseudoMetricSpace F] {K : ℝ≥0} {g : F → ℝ}
    {Z : Set F} (hg : LipschitzOnWith K g Z) :
    Set.EqOn (mcShaneExtension K g Z) g Z := by
  intro z hz
  have hZ : Z.Nonempty := ⟨z, hz⟩
  have : Nonempty Z := hZ.to_subtype
  rw [mcShaneExtension_def]
  refine le_antisymm ?_ (le_ciInf fun w ↦ ?_)
  · simpa using ciInf_le (mcShaneExtension_bddBelow hZ hg z) ⟨z, hz⟩
  · have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hg) z hz w.1 w.2
    rw [Real.dist_eq] at hlip
    have h1 : g z - g w.1 ≤ (K : ℝ) * dist z w.1 := (le_abs_self _).trans hlip
    linarith

/-- Existence of a global `K`-Lipschitz extension agreeing with `g` on nonempty `Z`. -/
theorem exists_lipschitzWith_eqOn_of_lipschitzOnWith {F : Type*} [PseudoMetricSpace F]
    {K : ℝ≥0} {g : F → ℝ} {Z : Set F} (hZ : Z.Nonempty) (hg : LipschitzOnWith K g Z) :
    ∃ g_ext : F → ℝ, LipschitzWith K g_ext ∧ Set.EqOn g_ext g Z :=
  ⟨mcShaneExtension K g Z, lipschitzWith_mcShaneExtension hZ hg, mcShaneExtension_eqOn hg⟩

/-- On `Metric.closedBall 0 R`, `mseLoss (·) y` is Lipschitz with constant `R + ‖y‖`. -/
theorem lipschitzOnWith_mseLoss_closedBall {c : ℕ} (y : EuclideanSpace ℝ (Fin c))
    {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (R + ‖y‖)) (fun z ↦ mseLoss z y) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Real.coe_toNNReal _ (add_nonneg hR (norm_nonneg y)), Real.dist_eq, dist_eq_norm,
    mseLoss_def, mseLoss_def]
  have hz₁_norm : ‖z₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁
  have hz₂_norm : ‖z₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₂
  have hn₁ : ‖z₁ - y‖ ≤ R + ‖y‖ := (norm_sub_le z₁ y).trans (add_le_add hz₁_norm le_rfl)
  have hn₂ : ‖z₂ - y‖ ≤ R + ‖y‖ := (norm_sub_le z₂ y).trans (add_le_add hz₂_norm le_rfl)
  have havg : (1 / 2 : ℝ) * (‖z₁ - y‖ + ‖z₂ - y‖) ≤ R + ‖y‖ := by linarith
  have hdiff : |(1 / 2 : ℝ) * ‖z₁ - y‖ ^ 2 - (1 / 2 : ℝ) * ‖z₂ - y‖ ^ 2| =
      (1 / 2 : ℝ) * (‖z₁ - y‖ + ‖z₂ - y‖) * |‖z₁ - y‖ - ‖z₂ - y‖| := by
    rw [show (1 / 2 : ℝ) * ‖z₁ - y‖ ^ 2 - (1 / 2 : ℝ) * ‖z₂ - y‖ ^ 2 =
        ((1 / 2 : ℝ) * (‖z₁ - y‖ + ‖z₂ - y‖)) * (‖z₁ - y‖ - ‖z₂ - y‖) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  rw [hdiff]
  have htri : |‖z₁ - y‖ - ‖z₂ - y‖| ≤ ‖z₁ - z₂‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - y) (z₂ - y)
  exact mul_le_mul havg htri (abs_nonneg _) (add_nonneg hR (norm_nonneg y))

/-- Bounded-domain Lipschitz regularity for `mseLoss (·) y` on the image of any bounded set `Ω`
under a Lipschitz map `T_vec`. -/
theorem exists_lipschitzOnWith_mseLoss_of_isBounded {m c : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ : Bornology.IsBounded Ω)
    (T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c)) {K_T : ℝ≥0}
    (hT : LipschitzWith K_T T_vec) (y : EuclideanSpace ℝ (Fin c)) :
    ∃ K_G : ℝ≥0, LipschitzOnWith K_G (fun z ↦ mseLoss z y) (T_vec '' Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall x₀
    let R := ‖T_vec x₀‖ + (K_T : ℝ) * max R₀ 0
    have hR : 0 ≤ R := by positivity
    have himg : T_vec '' Ω ⊆ Metric.closedBall 0 R := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx0 : dist x x₀ ≤ max R₀ 0 := (Metric.mem_closedBall.mp (hR₀ hx)).trans (le_max_left _ _)
      have hsub : ‖T_vec x - T_vec x₀‖ ≤ (K_T : ℝ) * dist x x₀ := by
        simpa [dist_eq_norm] using hT.dist_le_mul x x₀
      have htri : ‖T_vec x‖ ≤ ‖T_vec x₀‖ + ‖T_vec x - T_vec x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (T_vec x₀) (T_vec x - T_vec x₀)
      have hmul : (K_T : ℝ) * dist x x₀ ≤ (K_T : ℝ) * max R₀ 0 :=
        mul_le_mul_of_nonneg_left hx0 K_T.coe_nonneg
      linarith
    exact ⟨Real.toNNReal (R + ‖y‖), (lipschitzOnWith_mseLoss_closedBall y hR).mono himg⟩

private lemma log_lipschitzOnWith_Ici {δ : ℝ} (hδ : 0 < δ) {u v : ℝ} (hu : δ ≤ u) (hv : δ ≤ v) :
    |Real.log u - Real.log v| ≤ δ⁻¹ * |u - v| := by
  have hu_pos : 0 < u := lt_of_lt_of_le hδ hu
  have hv_pos : 0 < v := lt_of_lt_of_le hδ hv
  have hdir (a b : ℝ) (ha_pos : 0 < a) (hb : δ ≤ b) :
      Real.log a - Real.log b ≤ δ⁻¹ * |a - b| := by
    have hb_pos : 0 < b := lt_of_lt_of_le hδ hb
    rw [← Real.log_div ha_pos.ne' hb_pos.ne']
    calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      _ = (a - b) / b := by field_simp [hb_pos.ne']
      _ ≤ |a - b| / δ := div_le_div₀ (abs_nonneg _) (le_abs_self _) hδ hb
      _ = δ⁻¹ * |a - b| := by rw [div_eq_inv_mul]
  have hvu := hdir v u hv_pos hu
  rw [abs_sub_comm] at hvu
  exact abs_le.mpr ⟨by linarith, hdir u v hu_pos hv⟩

private lemma crossEntropyLoss_lipschitz_of_entry_ge {c : ℕ} {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) {δ : ℝ} (hδ : 0 < δ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin c)} (hz₁ : ∀ i, δ ≤ z₁.ofLp i) (hz₂ : ∀ i, δ ≤ z₂.ofLp i) :
    |crossEntropyLoss z₁ y - crossEntropyLoss z₂ y| ≤ δ⁻¹ * ‖z₁ - z₂‖ := by
  have hy0 : ∀ i : Fin c, 0 ≤ y.ofLp i := (isProbSimplexVec_iff.mp hy).1
  have hysum : ∑ i : Fin c, y.ofLp i = 1 := (isProbSimplexVec_iff.mp hy).2
  rw [crossEntropyLoss_def, crossEntropyLoss_def]
  calc |(-∑ i : Fin c, y.ofLp i * Real.log (z₁.ofLp i)) -
          (-∑ i : Fin c, y.ofLp i * Real.log (z₂.ofLp i))|
      = |∑ i : Fin c, y.ofLp i * (Real.log (z₂.ofLp i) - Real.log (z₁.ofLp i))| := by
          rw [neg_sub_neg, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin c, |y.ofLp i * (Real.log (z₂.ofLp i) - Real.log (z₁.ofLp i))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin c, y.ofLp i * (δ⁻¹ * ‖z₁ - z₂‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hy0 i), ← norm_sub_rev z₂ z₁]
          exact mul_le_mul_of_nonneg_left
            ((log_lipschitzOnWith_Ici hδ (hz₂ i) (hz₁ i)).trans
              (mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le (z₂ - z₁) i)
                (inv_nonneg.mpr hδ.le))) (hy0 i)
    _ = (∑ i : Fin c, y.ofLp i) * (δ⁻¹ * ‖z₁ - z₂‖) := (Finset.sum_mul _ _ _).symm
    _ = δ⁻¹ * ‖z₁ - z₂‖ := by rw [hysum, one_mul]

/-- Bounded-domain Lipschitz regularity for `crossEntropyLoss (·) y` on the image
`otClassificationOutputVec ψ_o lam T y '' Ω` for bounded `Ω`, $y \in \Delta^{c-1}$, $\lambda > 0$,
and $T \ge 0$. -/
theorem exists_lipschitzOnWith_crossEntropyLoss_otClassificationOutputVec {m c : ℕ}
    (ψ_o : Matrix (Fin c) (Fin m) ℝ) {lam T : ℝ} {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) (hlam : 0 < lam) (hT : 0 ≤ T)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ : Bornology.IsBounded Ω) :
    ∃ K_G : ℝ≥0, LipschitzOnWith K_G (fun z ↦ crossEntropyLoss z y)
      (otClassificationOutputVec ψ_o lam T y '' Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall x₀
    let Z₀ := otTerminalVec (classificationLoss ψ_o) lam T y x₀
    let R := ‖Z₀‖ + max R₀ 0
    let B := outputOpNorm ψ_o * R
    have hne_c : (Finset.univ : Finset (Fin c)).Nonempty := by
      rw [isProbSimplexVec_def] at hy; exact hy.nonempty
    have hc_pos : 0 < (c : ℝ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne_c)
    let δ := Real.exp (-2 * B) / (c : ℝ)
    have hδ_pos : 0 < δ := div_pos (Real.exp_pos _) hc_pos
    have hlower : ∀ z ∈ otClassificationOutputVec ψ_o lam T y '' Ω, ∀ i : Fin c, δ ≤ z.ofLp i := by
      rintro _ ⟨x, hx, rfl⟩ i
      rw [otClassificationOutputVec_apply, classificationOutput_apply, ofLp_softmaxVec_apply,
        Finset.softmax_apply]
      let Zx := otTerminalVec (classificationLoss ψ_o) lam T y x
      let u := outputLin ψ_o Zx
      have hZ_sub : ‖Zx - Z₀‖ ≤ ‖x - x₀‖ := by
        simpa only [Zx, Z₀, otTerminalVec_apply] using norm_proxTerminal_sub_le
          (G := classificationLoss ψ_o) (y := y) x x₀ hlam hT (convexOn_classificationLoss ψ_o hy)
          ((contDiff_classificationLoss ψ_o y).of_le one_le_two)
      have hx0 : ‖x - x₀‖ ≤ max R₀ 0 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hx : ‖x - x₀‖ ≤ R₀).trans
          (le_max_left _ _)
      have hZ_tri : ‖Zx‖ ≤ ‖Z₀‖ + ‖Zx - Z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le Z₀ (Zx - Z₀)
      have hZ_norm : ‖Zx‖ ≤ R := by dsimp [R]; linarith
      have hu_norm : ‖u‖ ≤ B :=
        (norm_outputLin_le ψ_o Zx).trans
          (mul_le_mul_of_nonneg_left hZ_norm (outputOpNorm_nonneg ψ_o))
      have hu_coord (j : Fin c) : |u.ofLp j| ≤ B := (PiLp.norm_apply_le u j).trans hu_norm
      have hnum : Real.exp (-B) ≤ Real.exp (u.ofLp i) :=
        Real.exp_le_exp.mpr (by linarith [(neg_le_abs (u.ofLp i)).trans (hu_coord i)])
      have hden_pos : 0 < ∑ j : Fin c, Real.exp (u.ofLp j) :=
        Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hne_c
      have hden_le : ∑ j : Fin c, Real.exp (u.ofLp j) ≤ (c : ℝ) * Real.exp B := by
        calc ∑ j : Fin c, Real.exp (u.ofLp j)
            ≤ ∑ _j : Fin c, Real.exp B :=
                Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hu_coord j))
          _ = (c : ℝ) * Real.exp B := by simp
      have hδ_eq : δ = Real.exp (-B) / ((c : ℝ) * Real.exp B) := by
        dsimp [δ]; rw [show -2 * B = -B - B by ring, Real.exp_sub, div_div, mul_comm (Real.exp B)]
      rw [hδ_eq]
      exact div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden_le
    refine ⟨Real.toNNReal δ⁻¹, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ_pos.le), Real.dist_eq, dist_eq_norm]
    exact crossEntropyLoss_lipschitz_of_entry_ge hy hδ_pos (hlower z₁ hz₁) (hlower z₂ hz₂)

end McShaneAndLossLipschitz

/-! ### 3. Deterministic Out-of-Distribution Generalization Bounds (Appendix H.3) -/

section DeterministicOODGeneralization

private lemma nonempty_of_compl_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : Set α} (hS : μ Sᶜ = 0) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h, Set.compl_empty, measure_univ] at hS
  exact one_ne_zero hS

private lemma ae_mem_of_compl_null {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hS : μ Sᶜ = 0) : ∀ᵐ x ∂μ, x ∈ S := by
  rw [ae_iff]
  exact hS

/-- Appendix H.3:
abstract deterministic out-of-distribution generalization bound over a Kantorovich ball
`VariationalAnalysis.kantorovichBall Ω μ₀ r` on a bounded domain `Ω`. -/
theorem ood_generalization_abstract {m c : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (hΩ_bdd : Bornology.IsBounded Ω)
    (T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c)) {C_T : ℝ} (hC_T : 0 ≤ C_T)
    (hT_lip : LipschitzWith (Real.toNNReal C_T) T_vec) (G : EuclideanSpace ℝ (Fin c) → ℝ)
    {K_G : ℝ≥0} (hG_lip : LipschitzOnWith K_G G (T_vec '' Ω))
    (μ₀ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ₀]
    (hμ₀_supp : μ₀ Ωᶜ = 0) {r : ℝ} (hr : 0 ≤ r)
    (hν : ν ∈ VariationalAnalysis.kantorovichBall Ω μ₀ r) :
    TauCeti.wassersteinEDist 1 ν μ₀ ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 1 ν μ₀).toReal ≤ r ∧
      |∫ x, G (T_vec x) ∂ν - ∫ x, G (T_vec x) ∂μ₀| ≤
        (K_G : ℝ) * C_T * (TauCeti.wassersteinEDist 1 ν μ₀).toReal ∧
      ∫ x, G (T_vec x) ∂ν ≤ ∫ x, G (T_vec x) ∂μ₀ + (K_G : ℝ) * C_T * r := by
  obtain ⟨hν_prob, hν_supp, hν_ball⟩ := (VariationalAnalysis.mem_kantorovichBall_iff).mp hν
  have hΩ_ne : Ω.Nonempty := nonempty_of_compl_null μ₀ hμ₀_supp
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  let G_ext := mcShaneExtension K_G G (T_vec '' Ω)
  have hG_ext_lip : LipschitzWith K_G G_ext :=
    lipschitzWith_mcShaneExtension (Set.Nonempty.image T_vec ⟨x₀, hx₀⟩) hG_lip
  have hG_ext_eq : Set.EqOn G_ext G (T_vec '' Ω) := mcShaneExtension_eqOn hG_lip
  have hμ₀_ae : ∀ᵐ x ∂μ₀, x ∈ Ω := ae_mem_of_compl_null hμ₀_supp
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Ω := ae_mem_of_compl_null hν_supp
  have hμ₀_mom : TauCeti.HasFiniteMoment 1 μ₀ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΩ_bdd hμ₀_ae
  have hν_mom : TauCeti.HasFiniteMoment 1 ν :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΩ_bdd hν_ae
  have hT_meas : Measurable T_vec := hT_lip.continuous.measurable
  have : IsProbabilityMeasure (μ₀.map T_vec) :=
    Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable |>.mpr inferInstance
  have : IsProbabilityMeasure (ν.map T_vec) :=
    Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable |>.mpr inferInstance
  have hμ₀_map_mom : TauCeti.HasFiniteMoment 1 (μ₀.map T_vec) :=
    hμ₀_mom.map (fun _ ↦ measurable_edist_right) hT_meas hT_lip
  have hν_map_mom : TauCeti.HasFiniteMoment 1 (ν.map T_vec) :=
    hν_mom.map (fun _ ↦ measurable_edist_right) hT_meas hT_lip
  have hW_ne_top : TauCeti.wassersteinEDist 1 ν μ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν_ball
  have hW_toReal : (TauCeti.wassersteinEDist 1 ν μ₀).toReal ≤ r := by
    simpa only [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hν_ball
  have hW_map_ne_top : TauCeti.wassersteinEDist 1 (ν.map T_vec) (μ₀.map T_vec) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hν_map_mom).mp hμ₀_map_mom
  have hpush : TauCeti.wassersteinEDist 1 (ν.map T_vec) (μ₀.map T_vec) ≤
      ENNReal.ofReal C_T * TauCeti.wassersteinEDist 1 ν μ₀ := by
    have hp := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist hT_meas hT_lip ν μ₀
    rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C_T hC_T] at hp
  have hW_map_toReal : (TauCeti.wassersteinEDist 1 (ν.map T_vec) (μ₀.map T_vec)).toReal ≤
      C_T * (TauCeti.wassersteinEDist 1 ν μ₀).toReal := by
    have hfin : ENNReal.ofReal C_T * TauCeti.wassersteinEDist 1 ν μ₀ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_ne_top
    have hto := ENNReal.toReal_mono hfin hpush
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_T] at hto
  have hint_μ₀ : Integrable G_ext (μ₀.map T_vec) :=
    hμ₀_map_mom.integrable_of_lipschitzWith hG_ext_lip
  have hint_ν : Integrable G_ext (ν.map T_vec) :=
    hν_map_mom.integrable_of_lipschitzWith hG_ext_lip
  have hKR := VariationalAnalysis.abs_integral_sub_integral_le_mul_toReal_wassersteinEDist_one
    hG_ext_lip hint_ν hint_μ₀ hW_map_ne_top
  have hmap_ν : ∫ z, G_ext z ∂(ν.map T_vec) = ∫ x, G (T_vec x) ∂ν := by
    rw [integral_map hT_meas.aemeasurable hG_ext_lip.continuous.aestronglyMeasurable]
    exact integral_congr_ae (hν_ae.mono fun x hx ↦ hG_ext_eq ⟨x, hx, rfl⟩)
  have hmap_μ₀ : ∫ z, G_ext z ∂(μ₀.map T_vec) = ∫ x, G (T_vec x) ∂μ₀ := by
    rw [integral_map hT_meas.aemeasurable hG_ext_lip.continuous.aestronglyMeasurable]
    exact integral_congr_ae (hμ₀_ae.mono fun x hx ↦ hG_ext_eq ⟨x, hx, rfl⟩)
  rw [hmap_ν, hmap_μ₀] at hKR
  have hdiff : |∫ x, G (T_vec x) ∂ν - ∫ x, G (T_vec x) ∂μ₀| ≤
      (K_G : ℝ) * C_T * (TauCeti.wassersteinEDist 1 ν μ₀).toReal := by
    calc |∫ x, G (T_vec x) ∂ν - ∫ x, G (T_vec x) ∂μ₀|
        ≤ (K_G : ℝ) * (TauCeti.wassersteinEDist 1 (ν.map T_vec) (μ₀.map T_vec)).toReal := hKR
      _ ≤ (K_G : ℝ) * (C_T * (TauCeti.wassersteinEDist 1 ν μ₀).toReal) :=
          mul_le_mul_of_nonneg_left hW_map_toReal K_G.coe_nonneg
      _ = (K_G : ℝ) * C_T * (TauCeti.wassersteinEDist 1 ν μ₀).toReal := by ring
  have hdet : ∫ x, G (T_vec x) ∂ν ≤ ∫ x, G (T_vec x) ∂μ₀ + (K_G : ℝ) * C_T * r := by
    have h1 := (abs_le.mp hdiff).2
    have h2 : (K_G : ℝ) * C_T * (TauCeti.wassersteinEDist 1 ν μ₀).toReal ≤ (K_G : ℝ) * C_T * r :=
      mul_le_mul_of_nonneg_left hW_toReal (mul_nonneg K_G.coe_nonneg hC_T)
    linarith
  exact ⟨hW_ne_top, hW_toReal, hdiff, hdet⟩

/-- Appendix H.3:
deterministic out-of-distribution generalization bound for regression OT-Transformers over any
bounded domain `Ω` and Wasserstein-1 ball `VariationalAnalysis.kantorovichBall Ω μ₀ r`. -/
theorem thm_ood_generalization_regression {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} (y : EuclideanSpace ℝ (Fin c)) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (hΩ_bdd : Bornology.IsBounded Ω) :
    let L := outputOpNorm ψ_o
    let T_vec := otRegressionOutputVec ψ_o lam T y
    ∃ K_G : ℝ≥0, LipschitzOnWith K_G (fun z ↦ mseLoss z y) (T_vec '' Ω) ∧
      ∀ (μ₀ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ₀]
        {r : ℝ}, μ₀ Ωᶜ = 0 → 0 ≤ r → ν ∈ VariationalAnalysis.kantorovichBall Ω μ₀ r →
        ∫ z, mseLoss z y ∂(ν.map T_vec) = ∫ x, mseLoss (T_vec x) y ∂ν ∧
        ∫ z, mseLoss z y ∂(μ₀.map T_vec) = ∫ x, mseLoss (T_vec x) y ∂μ₀ ∧
        |∫ z, mseLoss z y ∂(ν.map T_vec) - ∫ z, mseLoss z y ∂(μ₀.map T_vec)| ≤
          (K_G : ℝ) * (1 - T * L ^ 2 / lam)⁻¹ * L * (TauCeti.wassersteinEDist 1 ν μ₀).toReal ∧
        ∫ x, mseLoss (T_vec x) y ∂ν ≤
          ∫ x, mseLoss (T_vec x) y ∂μ₀ + r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹ := by
  intro L T_vec
  have hLip_T := lipschitzWith_otRegressionOutputVec ψ_o y hT hlam
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hT (sq_nonneg L)) hlam
  have hC_T : 0 ≤ (1 - T * L ^ 2 / lam)⁻¹ * L := mul_nonneg (inv_nonneg.mpr
    (sub_nonneg.mpr ((div_lt_one hlam_pos).mpr hlam).le)) (outputOpNorm_nonneg ψ_o)
  obtain ⟨K_G, hK_G⟩ := exists_lipschitzOnWith_mseLoss_of_isBounded Ω hΩ_bdd T_vec hLip_T y
  refine ⟨K_G, hK_G, fun μ₀ ν _ r hμ₀ hr hν ↦ ?_⟩
  have hmse_cont : Continuous (fun z : EuclideanSpace ℝ (Fin c) ↦ mseLoss z y) := by
    rw [funext fun z ↦ mseLoss_def z y]
    exact continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hT_ae_ν : AEMeasurable T_vec ν := hLip_T.continuous.measurable.aemeasurable
  have hT_ae_μ₀ : AEMeasurable T_vec μ₀ := hLip_T.continuous.measurable.aemeasurable
  have hmap_ν : ∫ z, mseLoss z y ∂(ν.map T_vec) = ∫ x, mseLoss (T_vec x) y ∂ν :=
    integral_map hT_ae_ν hmse_cont.aestronglyMeasurable
  have hmap_μ₀ : ∫ z, mseLoss z y ∂(μ₀.map T_vec) = ∫ x, mseLoss (T_vec x) y ∂μ₀ :=
    integral_map hT_ae_μ₀ hmse_cont.aestronglyMeasurable
  obtain ⟨_, _, hdiff, hdet⟩ := ood_generalization_abstract Ω hΩ_bdd T_vec hC_T hLip_T
    (fun z ↦ mseLoss z y) hK_G μ₀ ν hμ₀ hr hν
  refine ⟨hmap_ν, hmap_μ₀, ?_, ?_⟩
  · rw [hmap_ν, hmap_μ₀]
    simpa [mul_assoc] using hdiff
  · linarith [hdet, show r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹ =
      (K_G : ℝ) * ((1 - T * L ^ 2 / lam)⁻¹ * L) * r by ring]

/-- Appendix H.3:
deterministic out-of-distribution generalization bound for classification OT-Transformers over any
bounded domain `Ω` and Wasserstein-1 ball `VariationalAnalysis.kantorovichBall Ω μ₀ r`. -/
theorem thm_ood_generalization_classification {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} {y : EuclideanSpace ℝ (Fin c)} (hy : IsProbSimplexVec y) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (hΩ_bdd : Bornology.IsBounded Ω) :
    let L := outputOpNorm ψ_o
    let T_vec := otClassificationOutputVec ψ_o lam T y
    ∃ K_G : ℝ≥0, LipschitzOnWith K_G (fun z ↦ crossEntropyLoss z y) (T_vec '' Ω) ∧
      ∀ (μ₀ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ₀]
        {r : ℝ}, μ₀ Ωᶜ = 0 → 0 ≤ r → ν ∈ VariationalAnalysis.kantorovichBall Ω μ₀ r →
        ∫ z, crossEntropyLoss z y ∂(ν.map T_vec) = ∫ x, crossEntropyLoss (T_vec x) y ∂ν ∧
        ∫ z, crossEntropyLoss z y ∂(μ₀.map T_vec) = ∫ x, crossEntropyLoss (T_vec x) y ∂μ₀ ∧
        |∫ z, crossEntropyLoss z y ∂(ν.map T_vec) - ∫ z, crossEntropyLoss z y ∂(μ₀.map T_vec)| ≤
          (K_G : ℝ) * (1 - T * L ^ 2 / lam)⁻¹ * L * (TauCeti.wassersteinEDist 1 ν μ₀).toReal ∧
        ∫ x, crossEntropyLoss (T_vec x) y ∂ν ≤
          ∫ x, crossEntropyLoss (T_vec x) y ∂μ₀ + r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹ := by
  intro L T_vec
  have hLip_T := lipschitzWith_otClassificationOutputVec ψ_o hy hT hlam
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hT (sq_nonneg L)) hlam
  have hC_T : 0 ≤ (1 - T * L ^ 2 / lam)⁻¹ * L := mul_nonneg (inv_nonneg.mpr
    (sub_nonneg.mpr ((div_lt_one hlam_pos).mpr hlam).le)) (outputOpNorm_nonneg ψ_o)
  obtain ⟨K_G, hK_G⟩ :=
    exists_lipschitzOnWith_crossEntropyLoss_otClassificationOutputVec ψ_o hy hlam_pos hT Ω hΩ_bdd
  refine ⟨K_G, hK_G, fun μ₀ ν _ r hμ₀ hr hν ↦ ?_⟩
  have hce_meas : Measurable (fun z : EuclideanSpace ℝ (Fin c) ↦ crossEntropyLoss z y) := by
    rw [funext fun z ↦ crossEntropyLoss_def z y]
    refine Measurable.neg (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact measurable_const.mul
      (Real.measurable_log.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
  have hT_ae_ν : AEMeasurable T_vec ν := hLip_T.continuous.measurable.aemeasurable
  have hT_ae_μ₀ : AEMeasurable T_vec μ₀ := hLip_T.continuous.measurable.aemeasurable
  have hmap_ν : ∫ z, crossEntropyLoss z y ∂(ν.map T_vec) = ∫ x, crossEntropyLoss (T_vec x) y ∂ν :=
    integral_map hT_ae_ν hce_meas.aestronglyMeasurable
  have hmap_μ₀ :
      ∫ z, crossEntropyLoss z y ∂(μ₀.map T_vec) = ∫ x, crossEntropyLoss (T_vec x) y ∂μ₀ :=
    integral_map hT_ae_μ₀ hce_meas.aestronglyMeasurable
  obtain ⟨_, _, hdiff, hdet⟩ := ood_generalization_abstract Ω hΩ_bdd T_vec hC_T hLip_T
    (fun z ↦ crossEntropyLoss z y) hK_G μ₀ ν hμ₀ hr hν
  refine ⟨hmap_ν, hmap_μ₀, ?_, ?_⟩
  · rw [hmap_ν, hmap_μ₀]
    simpa [mul_assoc] using hdiff
  · linarith [hdet, show r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹ =
      (K_G : ℝ) * ((1 - T * L ^ 2 / lam)⁻¹ * L) * r by ring]

end DeterministicOODGeneralization

/-! ### 4. Sample Complexity Erratum and High-Probability Generalization (Appendix H.4) -/

section SampleComplexityAndGeneralization

/-- Counterexample to the unscaled sample-complexity display `\label{eq:sample_complexity}`:
for every dimension $d \ge 1$, there exists a fixed bounded two-point Borel probability law $\mu$
of diameter $D = 4$ supported on $S = \{p_-, p_+\} \subseteq \mathbb{R}^d$ such that for every
constant $C > 0$, there exist $N \ge 1$ and $\delta \in (0, 1]$ violating
$\mathbb{P}_{\mu^{\otimes N}}(W_1(\mu, \hat{\mu}_N) >
  C N^{-1/d} + \sqrt{\log(1/\delta)/N}) \le \delta$.
-/
theorem exists_counterexample_eq_sample_complexity_unscaled {d : ℕ} (hd : 1 ≤ d) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      MeasurableSet S ∧ S.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 4) ∧
      IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧
      ∀ C > 0, ∃ (N : ℕ) (hN : 1 ≤ N) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
        δ < (Measure.pi fun _ : Fin N ↦ μ).real
          {ω : Fin N → EuclideanSpace ℝ (Fin d) |
            C * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) + Real.sqrt (Real.log (1 / δ) / (N : ℝ)) <
              (TauCeti.wassersteinEDist 1 μ (@TauCeti.Probability.empiricalMeasureOfFintype _ _
                (Fin N) _ (Fin.pos_iff_nonempty.mp hN) ω :
                Measure (EuclideanSpace ℝ (Fin d)))).toReal} := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let pPlus : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • e₀
  let pMinus : EuclideanSpace ℝ (Fin d) := -(2 : ℝ) • e₀
  let S : Set (EuclideanSpace ℝ (Fin d)) := {pMinus, pPlus}
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac pMinus + (1 / 2 : ℝ≥0∞) • Measure.dirac pPlus
  have hdist : dist pMinus pPlus = 4 := by
    rw [dist_eq_norm, show pMinus - pPlus = (-4 : ℝ) • e₀ by dsimp only [pMinus, pPlus]; module,
      norm_smul, Real.norm_eq_abs, show |(-4 : ℝ)| = 4 by norm_num,
      show ‖e₀‖ = 1 by simp [e₀], mul_one]
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton pMinus).union (measurableSet_singleton pPlus)
  have hS_diam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 4 := by
    rintro x (rfl | rfl) y (rfl | rfl) <;>
      first | (rw [dist_self]; norm_num) | exact hdist.le | (rw [dist_comm]; exact hdist.le)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hsupp : μ Sᶜ = 0 := by
    simp [μ, Measure.dirac_apply' _ hS_meas.compl, show pMinus ∉ Sᶜ from fun h ↦ h (Or.inl rfl),
      show pPlus ∉ Sᶜ from fun h ↦ h (Or.inr rfl)]
  have hp_ne : pMinus ≠ pPlus := fun heq ↦ by
    have h0 : dist pMinus pPlus = 0 := by rw [heq, dist_self]
    linarith
  have hμ_pPlus : μ {pPlus} = (1 / 2 : ℝ≥0∞) := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton pPlus), hp_ne]
  refine ⟨S, μ, hS_meas, ⟨pMinus, Or.inl rfl⟩, hS_diam, hprob, hsupp, fun C hC ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * C) ^ d)
  let N : ℕ := max M 1
  have hN_ge1 : 1 ≤ N := le_max_right M 1
  have : NeZero N := ⟨by omega⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hN_gt : (2 * C) ^ d < (N : ℝ) := hM.trans_le (Nat.cast_le.mpr (le_max_left M 1))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let δ : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hterm1 : C * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) < 1 / 2 := by
    have hpow : (2 * C) < (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      have h1 : ((2 * C) ^ d) ^ ((1 : ℝ) / (d : ℝ)) < (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_lt_rpow (pow_nonneg (by positivity) d) hN_gt (one_div_pos.mpr hd_pos)
      rwa [← Real.rpow_natCast (2 * C) d, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
    have hinv : (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
      rw [neg_div, Real.rpow_neg hN_pos.le]
    rw [hinv]
    have hp2 : 0 < (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hN_pos _
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hp2 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm2 : Real.sqrt (Real.log (1 / δ) / (N : ℝ)) < 3 / 2 := by
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]
    have h1δ : 1 / δ = (2 : ℝ) ^ (N + 1) := by
      dsimp [δ]; rw [one_div, one_div, inv_pow, inv_inv]
    have hlog_le : Real.log (1 / δ) / (N : ℝ) ≤ 2 := by
      rw [h1δ, Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1; linarith
      calc ((N : ℝ) + 1) * Real.log 2 / (N : ℝ)
          ≤ (2 * (N : ℝ)) * 1 / (N : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hN_pos.le
              exact mul_le_mul hN1 hlog2.le (Real.log_nonneg (by norm_num)) (by positivity)
        _ = 2 := by field_simp [hN_pos.ne']
    have hsqrt2 : Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hlog_le
    have hlt32 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact lt_of_le_of_lt hsqrt2 hlt32
  let E_all : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {ω | ∀ m : Fin N, ω m = pPlus}
  have hE_sub : E_all ⊆ {ω | C * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
      Real.sqrt (Real.log (1 / δ) / (N : ℝ)) <
      (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal} := by
    intro ω hω
    have hemp_eq : (TauCeti.Probability.empiricalMeasureOfFintype ω :
        Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac pPlus := by
      rw [funext hω, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ← Finset.sum_smul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N),
        one_smul]
    have hf_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ edist x pPlus :=
      measurable_edist.comp (measurable_id.prodMk measurable_const)
    have hW_eq : (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal = 2 := by
      rw [hemp_eq, @TauCeti.wassersteinEDist_dirac_right _ _ _ _ measurable_edist 1 μ hprob pPlus,
        eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable]
      simp only [eNorm_eq_self, μ]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hf_meas, lintegral_dirac' _ hf_meas, edist_self, smul_zero, add_zero,
        smul_eq_mul, edist_dist, hdist, ENNReal.toReal_mul, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [Set.mem_ofPred_eq, hW_eq]; linarith
  have hE_prob : (Measure.pi fun _ : Fin N ↦ μ).real E_all = (1 / 2 : ℝ) ^ N := by
    have hset : E_all = Set.univ.pi fun _ : Fin N ↦ ({pPlus} : Set (EuclideanSpace ℝ (Fin d))) := by
      ext ω; simp [E_all]
    rw [hset, Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hμ_pPlus, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
  refine ⟨N, hN_ge1, δ, hδ_pos, hδ_le, ?_⟩
  refine lt_of_lt_of_le ?_ ((measureReal_mono hE_sub).trans' hE_prob.ge)
  dsimp [δ]; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N]

section FournierGuillinRadius

variable (C D : ℝ) (d N : ℕ) (δ : ℝ)

/-- Repaired diameter-scaled Fournier–Guillin concentration radius
$r(C, D, d, N, \delta) = C D \cdot \mathrm{empiricalWassersteinRateFactor}(d, N) +
D \sqrt{\log(1/\delta)/N}$ for Appendix H.4. -/
def fournierGuillinRadius : ℝ :=
  C * D * MeasureTheory.empiricalWassersteinRateFactor d N + D * Real.sqrt (Real.log (1 / δ) / N)

theorem fournierGuillinRadius_def :
    fournierGuillinRadius C D d N δ =
      C * D * MeasureTheory.empiricalWassersteinRateFactor d N +
        D * Real.sqrt (Real.log (1 / δ) / N) := by
  rfl

@[simp]
theorem fournierGuillinRadius_apply :
    fournierGuillinRadius C D d N δ =
      C * D * MeasureTheory.empiricalWassersteinRateFactor d N +
        D * Real.sqrt (Real.log (1 / δ) / N) := by
  rfl

end FournierGuillinRadius

/-- Nonnegativity of `fournierGuillinRadius C D d N δ` when `0 ≤ C`, `0 ≤ D`, and `N ≥ 1`. -/
theorem fournierGuillinRadius_nonneg {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (d N : ℕ) [NeZero N]
    (δ : ℝ) : 0 ≤ fournierGuillinRadius C D d N δ := by
  rw [fournierGuillinRadius_apply]
  exact add_nonneg (mul_nonneg (mul_nonneg hC hD)
    (MeasureTheory.empiricalWassersteinRateFactor_nonneg d N)) (mul_nonneg hD (Real.sqrt_nonneg _))

/-- For `3 ≤ d`, `fournierGuillinRadius C D d N δ` reduces to
$C D N^{-1/d} + D \sqrt{\log(1/\delta)/N}$. -/
theorem fournierGuillinRadius_of_ge_three (C D : ℝ) {d : ℕ} (hd : 3 ≤ d) (N : ℕ) (δ : ℝ) :
    fournierGuillinRadius C D d N δ =
      C * D * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) + D * Real.sqrt (Real.log (1 / δ) / N) := by
  rw [fournierGuillinRadius_apply, MeasureTheory.empiricalWassersteinRateFactor_of_ge_three hd]

private lemma pi_null_exists_notMem {m N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ] {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ_meas : MeasurableSet Ω)
    (hsupp : μ Ωᶜ = 0) :
    (Measure.pi fun _ : Fin N ↦ μ) {ω : Fin N → EuclideanSpace ℝ (Fin m) | ∃ i : Fin N, ω i ∉ Ω} =
      0 := by
  have hsub : {ω : Fin N → EuclideanSpace ℝ (Fin m) | ∃ i : Fin N, ω i ∉ Ω} =
      ⋃ i : Fin N, (Function.eval i ⁻¹' Ωᶜ) := by
    ext ω; simp
  rw [hsub]
  refine measure_iUnion_null fun i ↦ ?_
  have hmp : MeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin N ↦ μ) μ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) i
  rw [hmp.measure_preimage hΩ_meas.compl.nullMeasurableSet, hsupp]

private lemma empiricalMeasureOfFintype_compl_null {α : Type*} [MeasurableSpace α]
    {N : ℕ} [NeZero N] {Ω : Set α} (hΩ_meas : MeasurableSet Ω) {ω : Fin N → α}
    (hω : ∀ i : Fin N, ω i ∈ Ω) :
    (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure α) Ωᶜ = 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hΩ_meas.compl]
  have hsum : ∑ i : Fin N, Ωᶜ.indicator (1 : α → ℝ≥0∞) (ω i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem, hω i]
  rw [hsum, mul_zero]

/-- Repaired high-probability generalization bound across all dimensions `1 ≤ m` (Appendix H.4,
abstract form): with `μ^⊗N`-probability at least `1 - δ`, the true risk `𝔼_μ[G(T_vec X)]` is
bounded by the empirical risk plus `fournierGuillinRadius C D m N δ * K_G * C_T`. -/
theorem generalization_bound_high_prob_abstract {m c : ℕ} (hm : 1 ≤ m)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ_meas : MeasurableSet Ω)
    {D : ℝ} (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D)
    (T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c)) {C_T : ℝ} (hC_T : 0 ≤ C_T)
    (hT_lip : LipschitzWith (Real.toNNReal C_T) T_vec)
    (G : EuclideanSpace ℝ (Fin c) → ℝ) {K_G : ℝ≥0} (hG_lip : LipschitzOnWith K_G G (T_vec '' Ω)) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure μ], μ Ωᶜ = 0 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let r := fournierGuillinRadius C D m N δ
      (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin m) |
          ¬ (∫ x, G (T_vec x) ∂μ ≤
            (N : ℝ)⁻¹ * ∑ i : Fin N, G (T_vec (ω i)) + r * (K_G : ℝ) * C_T)} ≤ δ ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin m) |
          ∫ x, G (T_vec x) ∂μ ≤
            (N : ℝ)⁻¹ * ∑ i : Fin N, G (T_vec (ω i)) + r * (K_G : ℝ) * C_T} := by
  obtain ⟨C, hC_pos, hC⟩ :=
    MeasureTheory.measureReal_wassersteinEDist_one_empirical_gt_sqrt_div_le_all_dim hm
  refine ⟨C, hC_pos, fun N _ μ _ hsupp δ hδ_pos hδ_le ↦ ?_⟩
  dsimp only
  set r := fournierGuillinRadius C D m N δ
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hΩ_ne : Ω.Nonempty := nonempty_of_compl_null μ hsupp
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_iff.mpr ⟨D, hD⟩
  let G_ext := mcShaneExtension K_G G (T_vec '' Ω)
  have hG_ext_lip : LipschitzWith K_G G_ext :=
    lipschitzWith_mcShaneExtension (Set.Nonempty.image T_vec hΩ_ne) hG_lip
  have hG_ext_eq : Set.EqOn G_ext G (T_vec '' Ω) := mcShaneExtension_eqOn hG_lip
  have hr_nonneg : 0 ≤ r := fournierGuillinRadius_nonneg hC_pos.le hD_nonneg m N δ
  let B₁ : Set (Fin N → EuclideanSpace ℝ (Fin m)) :=
    {ω | r < (TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
      Measure (EuclideanSpace ℝ (Fin m)))).toReal}
  let B₂ : Set (Fin N → EuclideanSpace ℝ (Fin m)) := {ω | ∃ i : Fin N, ω i ∉ Ω}
  let Good : Set (Fin N → EuclideanSpace ℝ (Fin m)) :=
    {ω | ∫ x, G (T_vec x) ∂μ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, G (T_vec (ω i)) + r * (K_G : ℝ) * C_T}
  have hsub : Goodᶜ ⊆ B₁ ∪ B₂ := by
    intro ω hω
    by_cases hmem : ∀ i : Fin N, ω i ∈ Ω
    · left
      by_contra hnot
      dsimp only [B₁] at hnot
      rw [Set.mem_ofPred_eq, not_lt] at hnot
      have hω_supp : (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin m))) Ωᶜ = 0 :=
        empiricalMeasureOfFintype_compl_null hΩ_meas hmem
      have hW_fin : TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin m))) ≠ ⊤ := by
        obtain ⟨x₀, _⟩ := hΩ_ne
        have hμ_mom : TauCeti.HasFiniteMoment 1 μ :=
          TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΩ_bdd (ae_mem_of_compl_null hsupp)
        have hω_mom : TauCeti.HasFiniteMoment 1
            (TauCeti.Probability.empiricalMeasureOfFintype ω :
              Measure (EuclideanSpace ℝ (Fin m))) :=
          TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΩ_bdd (ae_mem_of_compl_null hω_supp)
        exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist hμ_mom).mp hω_mom
      have hball : μ ∈ VariationalAnalysis.kantorovichBall Ω
          (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin m))) r := by
        refine (VariationalAnalysis.mem_kantorovichBall_iff).mpr ⟨inferInstance, hsupp, ?_⟩
        rw [← ENNReal.ofReal_toReal hW_fin]
        exact ENNReal.ofReal_le_ofReal hnot
      have hdet := (ood_generalization_abstract Ω hΩ_bdd T_vec hC_T hT_lip G hG_lip
        (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (EuclideanSpace ℝ (Fin m))) μ
        hω_supp hr_nonneg hball).2.2.2
      have hemp_int : ∫ x, G (T_vec x) ∂(TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (EuclideanSpace ℝ (Fin m))) = (N : ℝ)⁻¹ * ∑ i : Fin N, G (T_vec (ω i)) := by
        have hae : ∀ᵐ x ∂(TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (EuclideanSpace ℝ (Fin m))), G (T_vec x) = G_ext (T_vec x) :=
          (ae_mem_of_compl_null hω_supp).mono fun x hx ↦ (hG_ext_eq ⟨x, hx, rfl⟩).symm
        rw [integral_congr_ae hae, TauCeti.Probability.integral_empiricalMeasureOfFintype
          (f := fun x ↦ G_ext (T_vec x))
          (hG_ext_lip.continuous.comp hT_lip.continuous).stronglyMeasurable]
        simp only [Fintype.card_fin, smul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ hG_ext_eq ⟨ω i, hmem i, rfl⟩
      rw [hemp_int] at hdet
      dsimp only [Good] at hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      exact hω (by linarith [hdet, show r * (K_G : ℝ) * C_T = (K_G : ℝ) * C_T * r by ring])
    · right; push Not at hmem; exact hmem
  have hB₂_null : (Measure.pi fun _ : Fin N ↦ μ).real B₂ = 0 := by
    rw [Measure.real_def, pi_null_exists_notMem μ hΩ_meas hsupp, ENNReal.toReal_zero]
  have hB₁_le : (Measure.pi fun _ : Fin N ↦ μ).real B₁ ≤ δ := by
    simpa [B₁, r, fournierGuillinRadius_apply] using
      hC N μ hΩ_meas hΩ_ne hsupp hD_nonneg hD hδ_pos hδ_le
  have hbad_le : (Measure.pi fun _ : Fin N ↦ μ).real Goodᶜ ≤ δ := by
    calc (Measure.pi fun _ : Fin N ↦ μ).real Goodᶜ
        ≤ (Measure.pi fun _ : Fin N ↦ μ).real (B₁ ∪ B₂) := measureReal_mono hsub
      _ ≤ (Measure.pi fun _ : Fin N ↦ μ).real B₁ + (Measure.pi fun _ : Fin N ↦ μ).real B₂ :=
            measureReal_union_le B₁ B₂
      _ ≤ δ + 0 := add_le_add hB₁_le hB₂_null.le
      _ = δ := add_zero δ
  have hcomp : (1 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ μ).real Good +
      (Measure.pi fun _ : Fin N ↦ μ).real Goodᶜ := by
    have h1 : Set.univ = Good ∪ Goodᶜ := (Set.union_compl_self Good).symm
    have h2 := measureReal_union_le Good Goodᶜ (μ := Measure.pi fun _ : Fin N ↦ μ)
    have huniv : (Measure.pi fun _ : Fin N ↦ μ).real Set.univ = 1 := probReal_univ
    rw [← h1, huniv] at h2
    exact h2
  exact ⟨hbad_le, by linarith⟩

/-- Dimension `3 ≤ m` specialization of `generalization_bound_high_prob_abstract` with explicit
rate `(N : ℝ) ^ (-(1 : ℝ) / (m : ℝ))`. -/
theorem generalization_bound_high_prob_of_ge_three {m c : ℕ} (hm : 3 ≤ m)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ_meas : MeasurableSet Ω)
    {D : ℝ} (hD_nonneg : 0 ≤ D) (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D)
    (T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c)) {C_T : ℝ} (hC_T : 0 ≤ C_T)
    (hT_lip : LipschitzWith (Real.toNNReal C_T) T_vec)
    (G : EuclideanSpace ℝ (Fin c) → ℝ) {K_G : ℝ≥0} (hG_lip : LipschitzOnWith K_G G (T_vec '' Ω)) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure μ], μ Ωᶜ = 0 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      let r := C * D * (N : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) + D * Real.sqrt (Real.log (1 / δ) / N)
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {ω : Fin N → EuclideanSpace ℝ (Fin m) |
          ∫ x, G (T_vec x) ∂μ ≤
            (N : ℝ)⁻¹ * ∑ i : Fin N, G (T_vec (ω i)) + r * (K_G : ℝ) * C_T} := by
  obtain ⟨C, hC_pos, hC⟩ := generalization_bound_high_prob_abstract (by omega) Ω hΩ_meas hD_nonneg
    hD T_vec hC_T hT_lip G hG_lip
  refine ⟨C, hC_pos, fun N _ μ _ hsupp δ hδ_pos hδ_le ↦ ?_⟩
  dsimp only
  rw [← fournierGuillinRadius_of_ge_three C D hm N δ]
  exact (hC N μ hsupp hδ_pos hδ_le).2

/-- Appendix H.4, repaired high-probability generalization bound
for regression OT-Transformers across all dimensions `1 ≤ m`. -/
theorem thm_generalization_bound_high_prob_regression {m c : ℕ} (hm : 1 ≤ m)
    (ψ_o : Matrix (Fin c) (Fin m) ℝ) {lam T : ℝ} (y : EuclideanSpace ℝ (Fin c)) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (hΩ_meas : MeasurableSet Ω) {D : ℝ} (hD_nonneg : 0 ≤ D)
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) :
    let L := outputOpNorm ψ_o
    let T_vec := otRegressionOutputVec ψ_o lam T y
    ∃ C > 0, ∃ K_G : ℝ≥0,
      LipschitzOnWith K_G (fun z ↦ mseLoss z y) (T_vec '' Ω) ∧
      ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ],
        μ Ωᶜ = 0 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        let r := fournierGuillinRadius C D m N δ
        1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
          {ω : Fin N → EuclideanSpace ℝ (Fin m) |
            ∫ x, mseLoss (T_vec x) y ∂μ ≤
              (N : ℝ)⁻¹ * ∑ i : Fin N, mseLoss (T_vec (ω i)) y +
                r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹} := by
  intro L T_vec
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_iff.mpr ⟨D, hD⟩
  have hLip_T := lipschitzWith_otRegressionOutputVec ψ_o y hT hlam
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hT (sq_nonneg L)) hlam
  have hC_T : 0 ≤ (1 - T * L ^ 2 / lam)⁻¹ * L := mul_nonneg (inv_nonneg.mpr
    (sub_nonneg.mpr ((div_lt_one hlam_pos).mpr hlam).le)) (outputOpNorm_nonneg ψ_o)
  obtain ⟨K_G, hK_G⟩ := exists_lipschitzOnWith_mseLoss_of_isBounded Ω hΩ_bdd T_vec hLip_T y
  obtain ⟨C, hC_pos, hC⟩ := generalization_bound_high_prob_abstract hm Ω hΩ_meas hD_nonneg hD T_vec
    hC_T hLip_T (fun z ↦ mseLoss z y) hK_G
  refine ⟨C, hC_pos, K_G, hK_G, fun N _ μ _ hsupp δ hδ_pos hδ_le ↦ ?_⟩
  dsimp only
  set r := fournierGuillinRadius C D m N δ
  have heq : {ω : Fin N → EuclideanSpace ℝ (Fin m) |
      ∫ x, mseLoss (T_vec x) y ∂μ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, mseLoss (T_vec (ω i)) y +
        r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹} =
      {ω : Fin N → EuclideanSpace ℝ (Fin m) |
      ∫ x, mseLoss (T_vec x) y ∂μ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, mseLoss (T_vec (ω i)) y +
        r * (K_G : ℝ) * ((1 - T * L ^ 2 / lam)⁻¹ * L)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [show r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹ =
      r * (K_G : ℝ) * ((1 - T * L ^ 2 / lam)⁻¹ * L) by ring]
  rw [heq]
  exact (hC N μ hsupp hδ_pos hδ_le).2

/-- Appendix H.4, repaired high-probability generalization bound
for classification OT-Transformers across all dimensions `1 ≤ m` and targets $y \in \Delta^{c-1}$.
-/
theorem thm_generalization_bound_high_prob_classification {m c : ℕ} (hm : 1 ≤ m)
    (ψ_o : Matrix (Fin c) (Fin m) ℝ) {lam T : ℝ} {y : EuclideanSpace ℝ (Fin c)}
    (hy : IsProbSimplexVec y) (hT : 0 ≤ T) (hlam : T * outputOpNorm ψ_o ^ 2 < lam)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ_meas : MeasurableSet Ω) {D : ℝ} (hD_nonneg : 0 ≤ D)
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) :
    let L := outputOpNorm ψ_o
    let T_vec := otClassificationOutputVec ψ_o lam T y
    ∃ C > 0, ∃ K_G : ℝ≥0,
      LipschitzOnWith K_G (fun z ↦ crossEntropyLoss z y) (T_vec '' Ω) ∧
      ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ],
        μ Ωᶜ = 0 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        let r := fournierGuillinRadius C D m N δ
        1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
          {ω : Fin N → EuclideanSpace ℝ (Fin m) |
            ∫ x, crossEntropyLoss (T_vec x) y ∂μ ≤
              (N : ℝ)⁻¹ * ∑ i : Fin N, crossEntropyLoss (T_vec (ω i)) y +
                r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹} := by
  intro L T_vec
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_iff.mpr ⟨D, hD⟩
  have hLip_T := lipschitzWith_otClassificationOutputVec ψ_o hy hT hlam
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hT (sq_nonneg L)) hlam
  have hC_T : 0 ≤ (1 - T * L ^ 2 / lam)⁻¹ * L := mul_nonneg (inv_nonneg.mpr
    (sub_nonneg.mpr ((div_lt_one hlam_pos).mpr hlam).le)) (outputOpNorm_nonneg ψ_o)
  obtain ⟨K_G, hK_G⟩ :=
    exists_lipschitzOnWith_crossEntropyLoss_otClassificationOutputVec ψ_o hy hlam_pos hT Ω hΩ_bdd
  obtain ⟨C, hC_pos, hC⟩ := generalization_bound_high_prob_abstract hm Ω hΩ_meas hD_nonneg hD T_vec
    hC_T hLip_T (fun z ↦ crossEntropyLoss z y) hK_G
  refine ⟨C, hC_pos, K_G, hK_G, fun N _ μ _ hsupp δ hδ_pos hδ_le ↦ ?_⟩
  dsimp only
  set r := fournierGuillinRadius C D m N δ
  have heq : {ω : Fin N → EuclideanSpace ℝ (Fin m) |
      ∫ x, crossEntropyLoss (T_vec x) y ∂μ ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, crossEntropyLoss (T_vec (ω i)) y +
          r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹} =
      {ω : Fin N → EuclideanSpace ℝ (Fin m) |
      ∫ x, crossEntropyLoss (T_vec x) y ∂μ ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N, crossEntropyLoss (T_vec (ω i)) y +
          r * (K_G : ℝ) * ((1 - T * L ^ 2 / lam)⁻¹ * L)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [show r * (K_G : ℝ) * L * (1 - T * L ^ 2 / lam)⁻¹ =
      r * (K_G : ℝ) * ((1 - T * L ^ 2 / lam)⁻¹ * L) by ring]
  rw [heq]
  exact (hC N μ hsupp hδ_pos hδ_le).2

end SampleComplexityAndGeneralization

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

/-- Multi-token, multi-class ($d = 2, n = 2, k = 2, H = 1, c = 2, T = 1, \lambda = 2, N = 4,
D = 2, \delta = 1/4$) intended-domain non-vacuity check: nonzero output weights (`outputOpNorm = 1`,
`T * L ^ 2 < lam`), non-vertex simplex target `y = ![1/3, 2/3]`, nontrivial `AttentionHead` and
`TransformerBlock`, non-degenerate two-point law `μ ≠ ν`, open-loop well-posedness,
non-intersecting optimal trajectories, forward-propagation stability, $W_2$ pushforward robustness,
and the `3/4`-probability classification generalization bound all hold jointly. -/
theorem exists_joint_ot_transformer_intended_domain_witness :
    let ψ_o : Matrix (Fin 2) (Fin (2 * 2)) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2 / 3]
    let head : AttentionHead 2 2 := ⟨1, 1, 1, 1⟩
    let blk : TransformerBlock 2 2 1 := ⟨fun _ ↦ head, fun u ↦ (1 / 2 : ℝ) • u⟩
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
    let lam : ℝ := 2
    let T : ℝ := 1
    let x₀ := vecFlatEquiv 2 2 X₀
    let x₁ := vecFlatEquiv 2 2 X₁
    ψ_o ≠ 0 ∧ outputOpNorm ψ_o = 1 ∧ T * outputOpNorm ψ_o ^ 2 < lam ∧ IsProbSimplexVec y ∧
      standardTransformerForward [blk] X₀ ≠ X₀ ∧ x₀ ≠ x₁ ∧
      (∃ γ u : ℝ → EuclideanSpace ℝ (Fin (2 * 2)),
        (IsControlledCurve 0 T x₀ γ u ∧
          ∀ γ' u' : ℝ → EuclideanSpace ℝ (Fin (2 * 2)), IsControlledCurve 0 T x₀ γ' u' →
            controlSampleObjective (classificationLoss ψ_o) lam 0 T y γ u ≤
              controlSampleObjective (classificationLoss ψ_o) lam 0 T y γ' u') ∧
        ∀ γ₁ u₁ : ℝ → EuclideanSpace ℝ (Fin (2 * 2)),
          IsControlledCurve 0 T x₀ γ₁ u₁ →
          (∀ γ' u' : ℝ → EuclideanSpace ℝ (Fin (2 * 2)), IsControlledCurve 0 T x₀ γ' u' →
            controlSampleObjective (classificationLoss ψ_o) lam 0 T y γ₁ u₁ ≤
              controlSampleObjective (classificationLoss ψ_o) lam 0 T y γ' u') →
          Set.EqOn γ₁ γ (Set.Icc 0 T) ∧ Set.EqOn u₁ u (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, optimalTrajectory (classificationLoss ψ_o) lam T y x₀ t ≠
        optimalTrajectory (classificationLoss ψ_o) lam T y x₁ t) ∧
      ‖otClassificationOutputMatrix ψ_o lam T y X₀ -
        otClassificationOutputMatrix ψ_o lam T y X₁‖ ≤ 4 ∧
      ∃ (S : Set (EuclideanSpace ℝ (Fin (2 * 2)))) (μ ν : Measure (EuclideanSpace ℝ (Fin (2 * 2))))
        (C : ℝ) (K_G : ℝ≥0),
        0 < C ∧ MeasurableSet S ∧ S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, dist a b ≤ 2) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ Sᶜ = 0 ∧ ν Sᶜ = 0 ∧ μ ≠ ν ∧
        TauCeti.wassersteinEDist 2 (μ.map (otClassificationOutputVec ψ_o lam T y))
            (ν.map (otClassificationOutputVec ψ_o lam T y)) ≤
          ENNReal.ofReal 2 * TauCeti.wassersteinEDist 2 μ ν ∧
        (3 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin 4 ↦ μ).real
          {ω : Fin 4 → EuclideanSpace ℝ (Fin (2 * 2)) |
            ∫ x, crossEntropyLoss (otClassificationOutputVec ψ_o lam T y x) y ∂μ ≤
              (4 : ℝ)⁻¹ * ∑ i : Fin 4,
                  crossEntropyLoss (otClassificationOutputVec ψ_o lam T y (ω i)) y +
                (C * 2 * (4 : ℝ) ^ (-(1 : ℝ) / 4) + 2 * Real.sqrt (Real.log 4 / 4)) *
                  (K_G : ℝ) * 2} := by
  intro ψ_o y head blk X₀ X₁ lam T x₀ x₁
  have hψ_ne : ψ_o ≠ 0 := fun h ↦ by
    have := congr_fun (congr_fun h 0) 0; norm_num [ψ_o] at this
  have hψ_apply (v : EuclideanSpace ℝ (Fin 4)) : ‖outputLin ψ_o v‖ ≤ ‖v‖ := by
    have hsq : ‖outputLin ψ_o v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      have h0 : (outputLin ψ_o v).ofLp 0 = v.ofLp 0 := by
        simp [ψ_o, ofLp_outputLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have h1 : (outputLin ψ_o v).ofLp 1 = v.ofLp 1 := by
        simp [ψ_o, ofLp_outputLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [h0, h1]
      nlinarith [sq_nonneg (v.ofLp 2), sq_nonneg (v.ofLp 3)]
    nlinarith [norm_nonneg (outputLin ψ_o v), norm_nonneg v]
  have hop_norm : outputOpNorm ψ_o = 1 := by
    rw [outputOpNorm_eq_opNorm_outputLin]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using hψ_apply v) ?_
    let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hout_norm : ‖outputLin ψ_o e0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e0, ψ_o, ofLp_outputLin_apply, Matrix.mulVec, dotProduct]
    simpa [he0_norm, hout_norm] using ContinuousLinearMap.le_opNorm (outputLin ψ_o) e0
  have hlam_gt : T * outputOpNorm ψ_o ^ 2 < lam := by norm_num [hop_norm, T, lam]
  have hy_simplex : IsProbSimplexVec y := isProbSimplexVec_iff.mpr ⟨fun i ↦ by
    fin_cases i <;> norm_num [y], by simp [y, Fin.sum_univ_two]; norm_num⟩
  have hblk_ne : standardTransformerForward [blk] X₀ ≠ X₀ := by
    intro h
    have hcol : tokenCol (blk.eval X₀) 0 = tokenCol X₀ 0 := by
      simpa [standardTransformerForward_cons, standardTransformerForward_nil] using
        congr_arg (fun M ↦ tokenCol M 0) h
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hcol
    rw [blk.tokenCol_eval] at hcoord
    dsimp only [blk] at hcoord
    let w := (Finset.univ : Finset (Fin 2)).softmax fun j' : Fin 2 ↦
      (((head.key * X₀)ᵀ *ᵥ (head.query *ᵥ (tokenCol X₀ 0).ofLp)) j') / Real.sqrt 2
    have hw0_pos : 0 < w 0 := Finset.softmax_pos (Finset.univ_nonempty) _ 0
    have hX0_id : X₀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; simp [X₀, Matrix.one_apply]
    have hu0 : (selfAttentionCol (fun _ : Fin 1 ↦ head) X₀ 0).ofLp 0 = 1 + w 0 := by
      rw [selfAttentionCol_def, matrixMHSAColWithLN_def]
      simp only [id_eq, PiLp.add_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, ofLp_tokenCol_apply, hX0_id, head, one_mul,
        Matrix.one_mulVec, Matrix.one_apply_eq, Matrix.transpose_one, Nat.cast_ofNat, w]
    have hleft : (selfAttentionCol (fun _ : Fin 1 ↦ head) X₀ 0 +
        (1 / 2 : ℝ) • selfAttentionCol (fun _ : Fin 1 ↦ head) X₀ 0).ofLp 0 =
        (3 / 2 : ℝ) * (1 + w 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0]
      ring
    have hright : (tokenCol X₀ 0).ofLp 0 = 1 := by simp [X₀]
    rw [hleft, hright] at hcoord
    linarith
  have hx_ne : x₀ ≠ x₁ := by
    intro h
    have hmat : X₀ = X₁ := (vecFlatEquiv 2 2).injective h
    have h00 := congr_fun (congr_fun hmat 0) 0
    norm_num [X₀, X₁] at h00
  have hwell := (thm_well_posed_openLoop_iff (lam := lam) x₀ (by norm_num : (0 : ℝ) < T)
    (convexOn_classificationLoss ψ_o hy_simplex)
    ((contDiff_classificationLoss ψ_o y).of_le one_le_two)).mpr (by norm_num [lam])
  have hchar : ∀ t ∈ Set.Icc 0 T, optimalTrajectory (classificationLoss ψ_o) lam T y x₀ t ≠
      optimalTrajectory (classificationLoss ψ_o) lam T y x₁ t :=
    prop_charact_HJB (by norm_num [lam]) (by norm_num [T])
      (convexOn_classificationLoss ψ_o hy_simplex)
      ((contDiff_classificationLoss ψ_o y).of_le one_le_two) hx_ne
  have hstab : ‖otClassificationOutputMatrix ψ_o lam T y X₀ -
      otClassificationOutputMatrix ψ_o lam T y X₁‖ ≤ 4 := by
    have hs := thm_stable_forward_classification ψ_o hy_simplex hy_simplex X₀ X₁
      (by norm_num [T]) hlam_gt
    have hfrob : frobeniusNorm (X₀ - X₁) = 2 := by
      rw [← sq_eq_sq₀ (frobeniusNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ← norm_vecMatrix,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [X₀, X₁]; norm_num
    refine le_trans hs ?_
    rw [hop_norm, hfrob, sub_self, norm_zero, mul_zero, add_zero]
    norm_num [T, lam]
  obtain ⟨_, pPlus, S, μ, hS_eq, hS_meas, hS_ne, _, hS_diam, hprob_μ, hsupp_μ, _, hval⟩ :=
    MeasureTheory.exists_twoPoint_empirical_w1_diameter_lower_bound (d := 4) (by omega)
      (D := 2) zero_lt_two 4
  let ν : Measure (EuclideanSpace ℝ (Fin 4)) := Measure.dirac pPlus
  have hpPlus_mem : pPlus ∈ S := by
    rw [hS_eq]
    exact Or.inr rfl
  have hsupp_ν : ν Sᶜ = 0 := by
    rw [Measure.dirac_apply' pPlus hS_meas.compl]
    simp [hpPlus_mem]
  have hμν_ne : μ ≠ ν := by
    intro heq
    have h1 := hval (fun _ ↦ pPlus) fun _ ↦ rfl
    have hemp_eq : (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin 4 ↦ pPlus) :
        Measure (EuclideanSpace ℝ (Fin 4))) = ν := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ← Finset.sum_smul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (by norm_num) (ENNReal.natCast_ne_top 4), one_smul]
    rw [hemp_eq, ← heq, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist,
      ENNReal.toReal_zero] at h1
    norm_num at h1
  have hw2 : TauCeti.wassersteinEDist 2 (μ.map (otClassificationOutputVec ψ_o lam T y))
      (ν.map (otClassificationOutputVec ψ_o lam T y)) ≤
      ENNReal.ofReal 2 * TauCeti.wassersteinEDist 2 μ ν := by
    have hw := thm_wasserstein_stab_l2_classification ψ_o hy_simplex (by norm_num [T])
      hlam_gt 2 μ ν
    dsimp only at hw
    rw [hop_norm] at hw
    have hw_eq : (1 - T * (1 : ℝ) ^ 2 / lam)⁻¹ * 1 = 2 := by norm_num [T, lam]
    rwa [hw_eq] at hw
  obtain ⟨C, hC_pos, K_G, _, hgen⟩ :=
    thm_generalization_bound_high_prob_classification (m := 4) (by omega) ψ_o hy_simplex
      (by norm_num [T]) hlam_gt S hS_meas (by norm_num) hS_diam
  have hg4 := hgen 4 μ hsupp_μ (δ := 1 / 4) (by norm_num) (by norm_num)
  dsimp only [fournierGuillinRadius] at hg4
  rw [MeasureTheory.empiricalWassersteinRateFactor_of_ge_three (by omega), hop_norm,
    show (1 - T * (1 : ℝ) ^ 2 / lam)⁻¹ = 2 by norm_num [T, lam],
    show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hg4
  simp only [Nat.cast_ofNat, mul_one] at hg4
  exact ⟨hψ_ne, hop_norm, hlam_gt, hy_simplex, hblk_ne, hx_ne, hwell, hchar, hstab,
    S, μ, ν, C, K_G, hC_pos, hS_meas, hS_ne, hS_diam, hprob_μ, inferInstance, hsupp_μ, hsupp_ν,
    hμν_ne, hw2, hg4⟩

end JointNonVacuity

end Papers.arxiv_2505_13499

end
