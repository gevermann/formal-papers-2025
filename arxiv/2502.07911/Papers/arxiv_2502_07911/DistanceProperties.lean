module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.MeasureTheory.Measure.Lattice
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Instances.Matrix

/-!
# Total Variation, Wasserstein, Scheffé, and Gaussian Distance Properties

This module establishes the general properties of total variation and Wasserstein-$p$ distances,
Scheffé's $L^1$ density identity and convergence lemma, and univariate and multivariate Gaussian
total variation and Wasserstein-$p$ formulas and continuity results for `arXiv:2502.07911v1` under
standard Lean axioms.

## Main declarations

- **Total variation**: `rvTvDist_eq_iSup_abs_measureReal_sub`, `probTvDist_map_add_left`,
  `rvTvDist_const_add`, `rvTvDist_const_add_right`, `probTvDist_map_smul`,
  `probTvDist_map_mul_left`, `rvTvDist_smul`, `continuous_probTvDist_map_add_left`,
  `tendsto_rvTvDist_const_add`, `tendsto_probTvDist_map_add_left_atTop`,
  `tendsto_rvTvDist_const_add_atTop`.
- **Wasserstein-$p$**: `hasFiniteMoment_map_of_memLp`, `wassersteinEDist_ne_top_of_hasFiniteMoment`,
  `wassersteinDist_comm`, `wassersteinDist_triangle`, `rvWassersteinDist_comm`,
  `rvWassersteinDist_triangle`, `wassersteinDist_map_add_left`, `rvWassersteinDist_const_add`,
  `rvWassersteinDist_const_add_right`, `wassersteinDist_map_smul`, `wassersteinDist_map_mul_left`,
  `rvWassersteinDist_smul`, `wassersteinDist_map_add_left_self`, `rvWassersteinDist_const_add_self`,
  `rvWassersteinDist_const_add_matrix_le`.
- **Scheffé and Gaussian**: `probTvDist_withDensity_eq_half_integral_abs_sub`,
  `tendsto_probTvDist_withDensity_of_tendsto_ae`, `probTvDist_gaussianReal_zero_eq_erf`,
  `probTvDist_gaussianReal_zero`, `tendsto_probTvDist_gaussianReal`,
  `tendsto_wassersteinDist_gaussianReal`, `eventually_posDef_of_tendsto`,
  `tendsto_probTvDist_multivariateGaussian`, `tendsto_wassersteinDist_multivariateGaussian`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`):
- Section 2, Remark 2.3 (`\label{e:totalvariationprofile}`, lines 277–316, 359–395) and Section 4,
  Remark 4.4 (lines 754–760): Scheffé's identity and Gaussian TV / Wasserstein formulas and limits.
- Appendix B, Lemma B.1 (`\label{lem:ptv}`, lines 1121–1178) and Appendix C, Lemma C.1
  (`\label{lem:basicwp}`, lines 1180–1246): total variation and Wasserstein-$p$ properties. In
  Lemma B.1(iii) (lines 1164–1170), shift continuity requires `P.map X₁ ≪ volume`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Basic Properties of Total Variation Distance -/

section TotalVariation

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Event-supremum formula $\mathrm{d}_{\mathrm{TV}}(X_1, X_2) = \sup_B |\mathbb{P}_{X_1}(B)
- \mathbb{P}_{X_2}(B)|$ for random variables under probability measures. -/
theorem rvTvDist_eq_iSup_abs_measureReal_sub {E : Type*} [MeasurableSpace E]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] {X₁ : Ω₁ → E} (hX₁ : AEMeasurable X₁ P₁)
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] {X₂ : Ω₂ → E} (hX₂ : AEMeasurable X₂ P₂) :
    rvTvDist P₁ X₁ P₂ X₂ =
      ⨆ (B : Set E) (_ : MeasurableSet B), |(P₁.map X₁).real B - (P₂.map X₂).real B| := by
  have : IsProbabilityMeasure (P₁.map X₁) := (Measure.isProbabilityMeasure_map_iff hX₁).2 ‹_›
  have : IsProbabilityMeasure (P₂.map X₂) := (Measure.isProbabilityMeasure_map_iff hX₂).2 ‹_›
  rw [rvTvDist_def]; exact probTvDist_eq_iSup_abs_measureReal_sub (P₁.map X₁) (P₂.map X₂)

/-- Left-translation invariance of normalized total variation distance on a measurable group. -/
theorem probTvDist_map_add_left {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (v : G) (μ ν : Measure G) : probTvDist (μ.map (v + ·)) (ν.map (v + ·)) = probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  simpa using congrArg ((1 / 2 : ℝ) * ·)
    (MeasureTheory.tvDist_map_eq_of_measurableEquiv (MeasurableEquiv.addLeft v) μ ν)

/-- Translation invariance $\mathrm{d}_{\mathrm{TV}}(v_1 + X_1, v_2 + X_2)
= \mathrm{d}_{\mathrm{TV}}((v_1 - v_2) + X_1, X_2)$ for deterministic shifts. -/
theorem rvTvDist_const_add {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {P₁ : Measure Ω₁} {X₁ : Ω₁ → G} (hX₁ : AEMeasurable X₁ P₁)
    {P₂ : Measure Ω₂} {X₂ : Ω₂ → G} (hX₂ : AEMeasurable X₂ P₂) (v₁ v₂ : G) :
    rvTvDist P₁ (fun ω ↦ v₁ + X₁ ω) P₂ (fun ω ↦ v₂ + X₂ ω) =
      rvTvDist P₁ (fun ω ↦ (v₁ - v₂) + X₁ ω) P₂ X₂ := by
  have h₁ : P₁.map (fun ω ↦ v₁ + X₁ ω) = (P₁.map fun ω ↦ (v₁ - v₂) + X₁ ω).map (v₂ + ·) := by
    refine Eq.trans ?_ (AEMeasurable.map_map_of_aemeasurable (measurable_const_add v₂).aemeasurable
      ((measurable_const_add (v₁ - v₂)).comp_aemeasurable hX₁)).symm
    congr 1; ext ω; dsimp only [Function.comp_apply]; abel
  have h₂ := (AEMeasurable.map_map_of_aemeasurable (measurable_const_add v₂).aemeasurable hX₂).symm
  rw [rvTvDist_def, rvTvDist_def, h₁]; exact h₂ ▸ probTvDist_map_add_left v₂ _ _

/-- Right-shifted translation invariance $\mathrm{d}_{\mathrm{TV}}(v_1 + X_1, v_2 + X_2)
= \mathrm{d}_{\mathrm{TV}}(X_1, (v_2 - v_1) + X_2)$ for deterministic shifts. -/
theorem rvTvDist_const_add_right {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {P₁ : Measure Ω₁} {X₁ : Ω₁ → G} (hX₁ : AEMeasurable X₁ P₁)
    {P₂ : Measure Ω₂} {X₂ : Ω₂ → G} (hX₂ : AEMeasurable X₂ P₂) (v₁ v₂ : G) :
    rvTvDist P₁ (fun ω ↦ v₁ + X₁ ω) P₂ (fun ω ↦ v₂ + X₂ ω) =
      rvTvDist P₁ X₁ P₂ (fun ω ↦ (v₂ - v₁) + X₂ ω) := by
  rw [rvTvDist_comm, rvTvDist_const_add hX₂ hX₁, rvTvDist_comm]

/-- Zero-homogeneity of normalized total variation distance under nonzero scalar multiplication. -/
theorem probTvDist_map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : c ≠ 0) (μ ν : Measure E) :
    probTvDist (μ.map (c • ·)) (ν.map (c • ·)) = probTvDist μ ν := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  rw [probTvDist_def, probTvDist_def]
  simpa [e] using congrArg ((1 / 2 : ℝ) * ·) (MeasureTheory.tvDist_map_eq_of_measurableEquiv e μ ν)

/-- Zero-homogeneity of normalized total variation distance under nonzero multiplication on
$\mathbb{R}$. -/
theorem probTvDist_map_mul_left {c : ℝ} (hc : c ≠ 0) (μ ν : Measure ℝ) :
    probTvDist (μ.map (c * ·)) (ν.map (c * ·)) = probTvDist μ ν := by
  simpa only [smul_eq_mul] using probTvDist_map_smul hc μ ν

/-- Zero-homogeneity $\mathrm{d}_{\mathrm{TV}}(c X_1, c X_2) = \mathrm{d}_{\mathrm{TV}}(X_1, X_2)$
for any nonzero scalar $c \in \mathbb{R}$. -/
theorem rvTvDist_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {c : ℝ} (hc : c ≠ 0) {P₁ : Measure Ω₁} {X₁ : Ω₁ → E} (hX₁ : AEMeasurable X₁ P₁)
    {P₂ : Measure Ω₂} {X₂ : Ω₂ → E} (hX₂ : AEMeasurable X₂ P₂) :
    rvTvDist P₁ (fun ω ↦ c • X₁ ω) P₂ (fun ω ↦ c • X₂ ω) = rvTvDist P₁ X₁ P₂ X₂ := by
  have h₁ :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_smul c).aemeasurable hX₁).symm
  have h₂ :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_smul c).aemeasurable hX₂).symm
  rw [rvTvDist_def, rvTvDist_def]; exact h₁ ▸ h₂ ▸ probTvDist_map_smul hc _ _

/-- Continuity of $v \mapsto \mathrm{d}_{\mathrm{TV}}(\mu \circ (v + \cdot)^{-1}, \mu)$ on
$\mathbb{R}^m$ when $\mu$ is finite and absolutely continuous with respect to Lebesgue measure. -/
theorem continuous_probTvDist_map_add_left {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ probTvDist (μ.map (v + ·)) μ := by
  refine ((continuous_const (y := (1 / 2 : ℝ))).mul
    (MeasureTheory.continuous_tvDist_dirac_conv_of_absolutelyContinuous
      (ρ := volume) hμ)).congr fun v ↦ ?_
  simp [probTvDist_def, Measure.dirac_conv]

/-- Continuity of $\mathrm{d}_{\mathrm{TV}}(v_\varepsilon + X_1, X_1)$ as $\|v_\varepsilon - v_0\|
\to 0$ when the law of $X_1$ on $\mathbb{R}^m$ is absolutely continuous with respect to Lebesgue
measure. -/
theorem tendsto_rvTvDist_const_add {m : ℕ} {ι : Type*} {l : Filter ι}
    {P : Measure Ω} [IsFiniteMeasure P] {X₁ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₁ : AEMeasurable X₁ P) (hX₁_ac : P.map X₁ ≪ volume)
    {v : ι → EuclideanSpace ℝ (Fin m)} {v₀ : EuclideanSpace ℝ (Fin m)}
    (hv : Tendsto (fun ε ↦ ‖v ε - v₀‖) l (𝓝 0)) :
    Tendsto (fun ε ↦ rvTvDist P (fun ω ↦ v ε + X₁ ω) P X₁) l
      (𝓝 (rvTvDist P (fun ω ↦ v₀ + X₁ ω) P X₁)) := by
  have : IsFiniteMeasure (P.map X₁) := Measure.isFiniteMeasure_map P X₁
  have hcont := ((continuous_probTvDist_map_add_left hX₁_ac).tendsto v₀).comp
    (tendsto_iff_norm_sub_tendsto_zero.mpr hv)
  have heq (w : EuclideanSpace ℝ (Fin m)) :
      rvTvDist P (fun ω ↦ w + X₁ ω) P X₁ = probTvDist ((P.map X₁).map (w + ·)) (P.map X₁) := by
    rw [rvTvDist_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_const_add w).aemeasurable hX₁]
    rfl
  simpa only [Function.comp_def, heq] using hcont

/-- Asymptotic total-variation orthogonality $\mathrm{d}_{\mathrm{TV}}(\mu \circ (v_i + \cdot)^{-1},
\mu) \to 1$ as $\|v_i\| \to \infty$ for any Borel probability measure $\mu$ on a seminormed group.
-/
theorem tendsto_probTvDist_map_add_left_atTop {E ι : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [IsProbabilityMeasure μ] {l : Filter ι} {v : ι → E}
    (hv : Tendsto (fun i ↦ ‖v i‖) l atTop) :
    Tendsto (fun i ↦ probTvDist (μ.map (v i + ·)) μ) l (𝓝 1) := by
  have hmono : Monotone fun n : ℕ ↦ Metric.closedBall (0 : E) (n : ℝ) := fun _ _ hab ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab)
  have hunion : (⋃ n : ℕ, Metric.closedBall (0 : E) (n : ℝ)) = univ := by ext x; simp
  have hreal : Tendsto (fun n : ℕ ↦ μ.real (Metric.closedBall (0 : E) (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp
        (hunion ▸ tendsto_measure_iUnion_atTop hmono)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (hreal.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < 1))).exists
  filter_upwards [hv.eventually (eventually_gt_atTop (2 * (N : ℝ)))] with i hi
  set B : Set E := Metric.closedBall (0 : E) (N : ℝ)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have : IsProbabilityMeasure (μ.map (v i + ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_add (v i)).aemeasurable).2 ‹_›
  have hdisj : Disjoint B ((v i + ·) ⁻¹' B) := Set.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    simp only [B, mem_preimage, Metric.mem_closedBall, dist_zero_right] at hx₁ hx₂
    exact hi.not_ge ((by abel_nf : ‖v i‖ = ‖(v i + x) - x‖) ▸ (norm_sub_le _ _).trans (by linarith))
  have hsum : μ.real B + μ.real ((v i + ·) ⁻¹' B) ≤ 1 := by
    rw [← measureReal_union hdisj (measurable_const_add (v i) hB)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hmap := map_measureReal_apply (μ := μ) (measurable_const_add (v i)) hB
  have habs := abs_measureReal_sub_le_probTvDist μ (μ.map (v i + ·)) hB
  rw [probTvDist_comm] at habs
  have hsub := le_abs_self (μ.real B - (μ.map (v i + ·)).real B)
  have hhigh := probTvDist_le_one (μ.map (v i + ·)) μ
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Displacement at infinity $\lim_{\varepsilon \to 0^+} \mathrm{d}_{\mathrm{TV}}(v_\varepsilon
+ X_1, X_1) = 1$ whenever $\|v_\varepsilon\| \to \infty$, without assuming absolute continuity. -/
theorem tendsto_rvTvDist_const_add_atTop {m : ℕ} {ι : Type*} {l : Filter ι}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₁ : AEMeasurable X₁ P) {v : ι → EuclideanSpace ℝ (Fin m)}
    (hv : Tendsto (fun ε ↦ ‖v ε‖) l atTop) :
    Tendsto (fun ε ↦ rvTvDist P (fun ω ↦ v ε + X₁ ω) P X₁) l (𝓝 1) := by
  have : IsProbabilityMeasure (P.map X₁) := (Measure.isProbabilityMeasure_map_iff hX₁).2 ‹_›
  have heq (ε : ι) : rvTvDist P (fun ω ↦ v ε + X₁ ω) P X₁ =
      probTvDist ((P.map X₁).map (v ε + ·)) (P.map X₁) := by
    rw [rvTvDist_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_const_add (v ε)).aemeasurable hX₁]
    rfl
  simpa only [heq] using tendsto_probTvDist_map_add_left_atTop (P.map X₁) hv

end TotalVariation

/-! ### 2. Basic Properties of Wasserstein Distance -/

section Wasserstein

variable {Ω Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [MeasurableSpace Ω₃]

/-- If $X \in L^p(P)$, its pushforward law $P \circ X^{-1}$ has finite $p$-th moment. -/
theorem hasFiniteMoment_map_of_memLp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {p : ℝ} {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (P.map X) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hXm 0]
  exact (memLp_congr_eNorm hX.aestronglyMeasurable
    (measurable_edist_left.comp_aemeasurable hXm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mp hX

/-- Two probability measures with finite $p$-th moments have finite Wasserstein-$p$ distance. -/
theorem wassersteinEDist_ne_top_of_hasFiniteMoment {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {p : ℝ}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).1 hν

/-- Symmetry of the real-valued Wasserstein-$p$ distance on a separable Borel pseudometric space. -/
theorem wassersteinDist_comm {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (p : ℝ) (μ ν : Measure X) :
    wassersteinDist p μ ν = wassersteinDist p ν μ := by
  rw [wassersteinDist_def, wassersteinDist_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Triangle inequality for the real-valued Wasserstein-$p$ distance ($p \ge 1$) between probability
measures with finite $p$-th moments on a standard Borel metric space. -/
theorem wassersteinDist_triangle {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X] {p : ℝ} (hp : 1 ≤ p)
    {μ ν ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    (hρ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ρ) :
    wassersteinDist p μ ρ ≤ wassersteinDist p μ ν + wassersteinDist p ν ρ := by
  have h₁ := wassersteinEDist_ne_top_of_hasFiniteMoment hμ hν
  have h₂ := wassersteinEDist_ne_top_of_hasFiniteMoment hν hρ
  rw [wassersteinDist_def, wassersteinDist_def, wassersteinDist_def, ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist (ENNReal.one_le_ofReal.mpr hp) μ ν ρ)

/-- Symmetry $\mathcal{W}_p(X_1, X_2) = \mathcal{W}_p(X_2, X_1)$ of random-variable Wasserstein-$p$
distance. -/
theorem rvWassersteinDist_comm {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (p : ℝ) (P₁ : Measure Ω₁) (X₁ : Ω₁ → X)
    (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) :
    rvWassersteinDist p P₁ X₁ P₂ X₂ = rvWassersteinDist p P₂ X₂ P₁ X₁ := by
  rw [rvWassersteinDist_def, rvWassersteinDist_def, wassersteinDist_comm]

/-- Triangle inequality $\mathcal{W}_p(X_1, X_3) \le \mathcal{W}_p(X_1, X_2)
+ \mathcal{W}_p(X_2, X_3)$ for $p \ge 1$ and $L^p$-integrable random vectors in a Polish normed
space. -/
theorem rvWassersteinDist_triangle {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp : 1 ≤ p)
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] {X₁ : Ω₁ → E}
    (hX₁ : MemLp X₁ (ENNReal.ofReal p) P₁)
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] {X₂ : Ω₂ → E}
    (hX₂ : MemLp X₂ (ENNReal.ofReal p) P₂)
    (P₃ : Measure Ω₃) [IsProbabilityMeasure P₃] {X₃ : Ω₃ → E}
    (hX₃ : MemLp X₃ (ENNReal.ofReal p) P₃) :
    rvWassersteinDist p P₁ X₁ P₃ X₃ ≤
      rvWassersteinDist p P₁ X₁ P₂ X₂ + rvWassersteinDist p P₂ X₂ P₃ X₃ := by
  have : IsProbabilityMeasure (P₁.map X₁) :=
    (Measure.isProbabilityMeasure_map_iff hX₁.aestronglyMeasurable.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (P₂.map X₂) :=
    (Measure.isProbabilityMeasure_map_iff hX₂.aestronglyMeasurable.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (P₃.map X₃) :=
    (Measure.isProbabilityMeasure_map_iff hX₃.aestronglyMeasurable.aemeasurable).2 ‹_›
  rw [rvWassersteinDist_def, rvWassersteinDist_def, rvWassersteinDist_def]
  exact wassersteinDist_triangle hp (hasFiniteMoment_map_of_memLp hX₁)
    (hasFiniteMoment_map_of_memLp hX₂) (hasFiniteMoment_map_of_memLp hX₃)

/-- Left-translation invariance of the Wasserstein-$p$ distance on a seminormed group. -/
theorem wassersteinDist_map_add_left {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (p : ℝ) (v : E) (μ ν : Measure E) :
    wassersteinDist p (μ.map (v + ·)) (ν.map (v + ·)) = wassersteinDist p μ ν := by
  rw [wassersteinDist_def, wassersteinDist_def, TauCeti.wassersteinEDist_map_add_left]

/-- Translation invariance $\mathcal{W}_p(v_1 + X_1, v_2 + X_2)
= \mathcal{W}_p((v_1 - v_2) + X_1, X_2)$ for deterministic shifts. -/
theorem rvWassersteinDist_const_add {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (p : ℝ) {P₁ : Measure Ω₁} {X₁ : Ω₁ → E} (hX₁ : AEMeasurable X₁ P₁)
    {P₂ : Measure Ω₂} {X₂ : Ω₂ → E} (hX₂ : AEMeasurable X₂ P₂) (v₁ v₂ : E) :
    rvWassersteinDist p P₁ (fun ω ↦ v₁ + X₁ ω) P₂ (fun ω ↦ v₂ + X₂ ω) =
      rvWassersteinDist p P₁ (fun ω ↦ (v₁ - v₂) + X₁ ω) P₂ X₂ := by
  have h₁ : P₁.map (fun ω ↦ v₁ + X₁ ω) = (P₁.map fun ω ↦ (v₁ - v₂) + X₁ ω).map (v₂ + ·) := by
    refine Eq.trans ?_ (AEMeasurable.map_map_of_aemeasurable (measurable_const_add v₂).aemeasurable
      ((measurable_const_add (v₁ - v₂)).comp_aemeasurable hX₁)).symm
    congr 1; ext ω; dsimp only [Function.comp_apply]; abel
  have h₂ := (AEMeasurable.map_map_of_aemeasurable (measurable_const_add v₂).aemeasurable hX₂).symm
  rw [rvWassersteinDist_def, rvWassersteinDist_def, h₁]
  exact h₂ ▸ wassersteinDist_map_add_left p v₂ _ _

/-- Right-shifted translation invariance $\mathcal{W}_p(v_1 + X_1, v_2 + X_2)
= \mathcal{W}_p(X_1, (v_2 - v_1) + X_2)$ for Wasserstein-$p$ distance. -/
theorem rvWassersteinDist_const_add_right {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [MeasurableAdd E]
    (p : ℝ) {P₁ : Measure Ω₁} {X₁ : Ω₁ → E} (hX₁ : AEMeasurable X₁ P₁)
    {P₂ : Measure Ω₂} {X₂ : Ω₂ → E} (hX₂ : AEMeasurable X₂ P₂) (v₁ v₂ : E) :
    rvWassersteinDist p P₁ (fun ω ↦ v₁ + X₁ ω) P₂ (fun ω ↦ v₂ + X₂ ω) =
      rvWassersteinDist p P₁ X₁ P₂ (fun ω ↦ (v₂ - v₁) + X₂ ω) := by
  rw [rvWassersteinDist_comm, rvWassersteinDist_const_add p hX₂ hX₁, rvWassersteinDist_comm]

private lemma lipschitzWith_const_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) := fun x y ↦ by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
    ENNReal.ofReal_mul (norm_nonneg c), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma wassersteinEDist_map_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {q : ℝ≥0∞} {c : ℝ} (hc : c ≠ 0) (μ ν : Measure E) :
    TauCeti.wassersteinEDist q (μ.map (c • ·)) (ν.map (c • ·)) =
      (‖c‖₊ : ℝ≥0∞) * TauCeti.wassersteinEDist q μ ν := by
  have hc_nn : ‖c‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hc
  have hle₁ := TauCeti.wassersteinEDist_map_le_mul_of_ne_zero (p := q) measurable_edist
    (measurable_const_smul c) (lipschitzWith_const_smul c) hc_nn μ ν
  have hle₂ := TauCeti.wassersteinEDist_map_le_mul_of_ne_zero (p := q) measurable_edist
    (measurable_const_smul c⁻¹) (lipschitzWith_const_smul c⁻¹)
    (nnNorm_ne_zero_iff.mpr (inv_ne_zero hc)) (μ.map (c • ·)) (ν.map (c • ·))
  have hmap (ρ : Measure E) : (ρ.map (c • ·)).map (c⁻¹ • ·) = ρ := by
    rw [Measure.map_map (measurable_const_smul c⁻¹) (measurable_const_smul c)]
    rw [show ((c⁻¹ • ·) ∘ (c • ·) : E → E) = id from funext fun x ↦ inv_smul_smul₀ hc x,
      Measure.map_id]
  rw [hmap μ, hmap ν, nnNorm_inv, ENNReal.coe_inv hc_nn] at hle₂
  refine le_antisymm hle₁ ((by gcongr : (‖c‖₊ : ℝ≥0∞) * TauCeti.wassersteinEDist q μ ν ≤
    (‖c‖₊ : ℝ≥0∞) * ((‖c‖₊ : ℝ≥0∞)⁻¹ * _)).trans_eq ?_)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc_nn) ENNReal.coe_ne_top, one_mul]

/-- Absolute one-homogeneity $\mathcal{W}_p(\mu \circ (c \cdot)^{-1}, \nu \circ (c \cdot)^{-1})
= |c|\, \mathcal{W}_p(\mu, \nu)$ on a separable real Borel normed space. -/
theorem wassersteinDist_map_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (p c : ℝ) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinDist p (μ.map (c • ·)) (ν.map (c • ·)) = |c| * wassersteinDist p μ ν := by
  by_cases hc : c = 0
  · subst hc
    have h0 (ρ : Measure E) [IsProbabilityMeasure ρ] : ρ.map ((0 : ℝ) • ·) = Measure.dirac 0 := by
      simp [zero_smul]
    rw [h0 μ, h0 ν, wassersteinDist_self, abs_zero, zero_mul]
  · rw [wassersteinDist_def, wassersteinDist_def, wassersteinEDist_map_smul_of_ne_zero hc,
      ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs]

/-- Absolute one-homogeneity of the Wasserstein-$p$ distance under multiplication on $\mathbb{R}$.
-/
theorem wassersteinDist_map_mul_left (p c : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinDist p (μ.map (c * ·)) (ν.map (c * ·)) = |c| * wassersteinDist p μ ν := by
  simpa only [smul_eq_mul] using wassersteinDist_map_smul p c μ ν

/-- One-homogeneity $\mathcal{W}_p(c X_1, c X_2) = |c|\, \mathcal{W}_p(X_1, X_2)$ for measurable
random vectors under probability measures and any scalar $c \in \mathbb{R}$. -/
theorem rvWassersteinDist_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (p c : ℝ)
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {X₁ : Ω₁ → E} (hX₁ : AEMeasurable X₁ P₁)
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {X₂ : Ω₂ → E} (hX₂ : AEMeasurable X₂ P₂) :
    rvWassersteinDist p P₁ (fun ω ↦ c • X₁ ω) P₂ (fun ω ↦ c • X₂ ω) =
      |c| * rvWassersteinDist p P₁ X₁ P₂ X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := (Measure.isProbabilityMeasure_map_iff hX₁).2 ‹_›
  have : IsProbabilityMeasure (P₂.map X₂) := (Measure.isProbabilityMeasure_map_iff hX₂).2 ‹_›
  have h₁ :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_smul c).aemeasurable hX₁).symm
  have h₂ :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_smul c).aemeasurable hX₂).symm
  rw [rvWassersteinDist_def, rvWassersteinDist_def]
  exact h₁ ▸ h₂ ▸ wassersteinDist_map_smul p c _ _

/-- Exact shift-additivity $\mathcal{W}_p(\mu \circ (v_1 + \cdot)^{-1}, \mu) = \|v_1\|$ for any
Borel probability measure $\mu$ on a separable real normed space and any $p \ge 1$. -/
theorem wassersteinDist_map_add_left_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp : 1 ≤ p)
    (μ : Measure E) [IsProbabilityMeasure μ] (v₁ : E) :
    wassersteinDist p (μ.map (v₁ + ·)) μ = ‖v₁‖ := by
  rw [wassersteinDist_comm, wassersteinDist_def, show (v₁ + · : E → E) = (· + v₁) from
    funext (add_comm v₁), TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist
    (ENNReal.one_le_ofReal.mpr hp) μ v₁, toReal_eNorm]

/-- Shift-additivity $\mathcal{W}_p(v_1 + X_1, X_1) = \|v_1\|$ for any $p \ge 1$, deterministic
vector $v_1$, and measurable random vector $X_1$ under a probability measure. -/
theorem rvWassersteinDist_const_add_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp : 1 ≤ p)
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → E} (hX₁ : AEMeasurable X₁ P) (v₁ : E) :
    rvWassersteinDist p P (fun ω ↦ v₁ + X₁ ω) P X₁ = ‖v₁‖ := by
  have : IsProbabilityMeasure (P.map X₁) := (Measure.isProbabilityMeasure_map_iff hX₁).2 ‹_›
  have h₁ := (AEMeasurable.map_map_of_aemeasurable (measurable_const_add v₁).aemeasurable hX₁).symm
  rw [rvWassersteinDist_def]; exact h₁ ▸ wassersteinDist_map_add_left_self hp (P.map X₁) v₁

private lemma norm_toEuclideanCLM_le_frobenius {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) C u‖ ≤
      Real.sqrt (∑ j : Fin m, ∑ k : Fin m, (C j k) ^ 2) * ‖u‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) C u‖ ^ 2 ≤
      (∑ j : Fin m, ∑ k : Fin m, (C j k) ^ 2) * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcoord : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) C u j = ∑ k, C j k * u k := by
      simp [Matrix.mulVec, dotProduct]
    have hu_sq : (∑ k : Fin m, (u k) ^ 2) = ∑ k : Fin m, ‖u k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [Real.norm_eq_abs, sq_abs, hcoord, ← hu_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C j) (fun k ↦ u k)
  have hF0 : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, (C j k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) C u)),
    ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hF0]
  exact Real.sqrt_le_sqrt hsq

private lemma wassersteinEDist_map_same_le_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (q : ℝ≥0∞) (P : Measure Ω)
    {f₁ f₂ : Ω → E} (hf₁ : AEStronglyMeasurable f₁ P) (hf₂ : AEStronglyMeasurable f₂ P) :
    TauCeti.wassersteinEDist q (P.map f₁) (P.map f₂) ≤ eLpNorm (fun ω ↦ f₁ ω - f₂ ω) q P := by
  have hdiag : Measurable fun ω : Ω ↦ (ω, ω) := measurable_id.prodMk measurable_id
  have hcoup : TauCeti.IsCoupling (P.map fun ω ↦ (ω, ω)) P P :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm hcoup hf₁ hf₂).trans ?_
  have hd : AEStronglyMeasurable (fun z : Ω × Ω ↦ edist (f₁ z.1) (f₂ z.2))
      (P.map fun ω ↦ (ω, ω)) :=
    (measurable_edist.comp_aemeasurable
      ((hf₁.aemeasurable.comp_quasiMeasurePreserving
        hcoup.measurePreserving_fst.quasiMeasurePreserving).prodMk
       (hf₂.aemeasurable.comp_quasiMeasurePreserving
        hcoup.measurePreserving_snd.quasiMeasurePreserving))).aestronglyMeasurable
  rw [eLpNorm_map_measure hd hdiag.aemeasurable]
  simpa only [Function.comp_def, eDist_eq_eNorm_sub] using
    (eLpNorm_eNorm (p := q) (fun ω ↦ f₁ ω - f₂ ω) (hf₁.sub hf₂)).le

/-- Synchronous-coupling shift and matrix-scaling bound
$\mathcal{W}_p(v_1 + M_1 X_1, v_2 + M_2 X_1) \le \|v_1 - v_2\|
+ \|M_1 - M_2\|_{\mathrm{F}} (\mathbb{E}[\|X_1\|^p])^{1/p}$ for $p \ge 1$ and $X_1 \in L^p(P)$. -/
theorem rvWassersteinDist_const_add_matrix_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ : Ω → EuclideanSpace ℝ (Fin m)} (hX₁ : MemLp X₁ (ENNReal.ofReal p) P)
    (v₁ v₂ : EuclideanSpace ℝ (Fin m)) (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ) :
    rvWassersteinDist p P
        (fun ω ↦ v₁ + Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M₁ (X₁ ω)) P
        (fun ω ↦ v₂ + Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M₂ (X₁ ω)) ≤
      ‖v₁ - v₂‖ + Real.sqrt (∑ j : Fin m, ∑ k : Fin m, ((M₁ - M₂) j k) ^ 2) *
        (∫ ω, ‖X₁ ω‖ ^ p ∂P) ^ (1 / p) := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  let L₁ := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M₁
  let L₂ := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M₂
  let L := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (M₁ - M₂)
  set F : ℝ := Real.sqrt (∑ j : Fin m, ∑ k : Fin m, ((M₁ - M₂) j k) ^ 2)
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hLeLp : eLpNorm (fun ω ↦ L (X₁ ω)) q P ≤ ENNReal.ofReal F * eLpNorm X₁ q P := by
    have hpt : ∀ᵐ ω ∂P, ‖L (X₁ ω)‖₊ ≤ F.toNNReal * ‖X₁ ω‖₊ := Eventually.of_forall fun ω ↦ by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal F hF0, coe_nnNorm, coe_nnNorm]
      exact norm_toEuclideanCLM_le_frobenius (M₁ - M₂) (X₁ ω)
    simpa [ENNReal.ofReal, ENNReal.smul_def] using eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (L.continuous.comp_aestronglyMeasurable hX₁.aestronglyMeasurable) hpt q
  have hed : TauCeti.wassersteinEDist q (P.map fun ω ↦ v₁ + L₁ (X₁ ω))
      (P.map fun ω ↦ v₂ + L₂ (X₁ ω)) ≤ ‖v₁ - v₂‖ₑ + ENNReal.ofReal F * eLpNorm X₁ q P := by
    refine (wassersteinEDist_map_same_le_eLpNorm (f₁ := fun ω ↦ v₁ + L₁ (X₁ ω))
      (f₂ := fun ω ↦ v₂ + L₂ (X₁ ω)) q P
      (aestronglyMeasurable_const.add (L₁.continuous.comp_aestronglyMeasurable
        hX₁.aestronglyMeasurable))
      (aestronglyMeasurable_const.add (L₂.continuous.comp_aestronglyMeasurable
        hX₁.aestronglyMeasurable))).trans ?_
    rw [show (fun ω ↦ (v₁ + L₁ (X₁ ω)) - (v₂ + L₂ (X₁ ω))) =
      ((fun _ : Ω ↦ v₁ - v₂) + fun ω ↦ L (X₁ ω)) from
      funext fun ω ↦ by simp [L, L₁, L₂, map_sub, add_sub_add_comm]]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one]
    exact add_le_add le_rfl hLeLp
  have hmul_fin : ENNReal.ofReal F * eLpNorm X₁ q P ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX₁.eLpNorm_ne_top
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, hmul_fin⟩) hed
  rw [ENNReal.toReal_add eNorm_ne_top hmul_fin, toReal_eNorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hF0, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hX₁.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, ← one_div] at htoReal
  rw [rvWassersteinDist_def, wassersteinDist_def]; exact htoReal

end Wasserstein

/-! ### 3. Scheffé's Identity and Gaussian Total Variation / Wasserstein Helpers -/

section ScheffeAndGaussian

/-- Scheffé's identity $\mathrm{d}_{\mathrm{TV}}(f\,\mathrm{d}\rho, g\,\mathrm{d}\rho)
= \frac{1}{2} \int |f - g|\,\mathrm{d}\rho$ for nonnegative $\rho$-integrable densities $f, g$. -/
theorem probTvDist_withDensity_eq_half_integral_abs_sub {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) {f g : α → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    (hf0 : ∀ᵐ x ∂ρ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂ρ, 0 ≤ g x) :
    probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ρ := by
  have hmass (h : α → ℝ) (hh : Integrable h ρ) (hh0 : ∀ᵐ x ∂ρ, 0 ≤ h x) :
      IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (h x)) ∧
        (ρ.withDensity fun x ↦ ENNReal.ofReal (h x)).real univ = ∫ x, h x ∂ρ := by
    have hli := (ofReal_integral_eq_lintegral_ofReal hh hh0).symm
    refine ⟨isFiniteMeasure_withDensity (hli ▸ ENNReal.ofReal_ne_top), ?_⟩
    rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hli,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hh0)]
  have ⟨_, hμ⟩ := hmass f hf hf0
  have ⟨_, hν⟩ := hmass g hg hg0
  have hmin_int : Integrable (fun x ↦ min (f x) (g x)) ρ := hf.inf hg
  have hinf_eq : (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) ⊓
      (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ρ.withDensity fun x ↦ ENNReal.ofReal (min (f x) (g x)) := by
    rw [Measure.withDensity_inf_of_aemeasurable ρ hf.aemeasurable.ennreal_ofReal
      hg.aemeasurable.ennreal_ofReal]
    congr 1; ext x; exact (Monotone.map_min fun _ _ h ↦ ENNReal.ofReal_le_ofReal h).symm
  have hinf := hinf_eq ▸ (hmass _ hmin_int (hf0.mp (hg0.mono fun _ hg fx ↦ le_min fx hg))).2
  have hid := ProbabilityTheory.two_mul_inf_real_univ_add_tvDist
    (μ := ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
    (ν := ρ.withDensity fun x ↦ ENNReal.ofReal (g x))
  rw [hμ, hν, hinf] at hid; rw [probTvDist_def]; congr 1
  have hlin : tvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ∫ x, (f x + g x - 2 * min (f x) (g x)) ∂ρ := by
    rw [integral_sub (show Integrable (fun x ↦ f x + g x) ρ from hf.add hg)
      (hmin_int.const_mul 2), integral_add hf hg, integral_const_mul]
    linarith
  refine hlin.trans (integral_congr_ae <| Eventually.of_forall fun x ↦ ?_)
  dsimp only; rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- Scheffé's lemma along a countably generated filter: if nonnegative $\rho$-integrable densities
$f_i$ converge $\rho$-a.e. to $g$ and $\int f_i\,\mathrm{d}\rho \to \int g\,\mathrm{d}\rho$, then
$\mathrm{d}_{\mathrm{TV}}(f_i\,\mathrm{d}\rho, g\,\mathrm{d}\rho) \to 0$. -/
theorem tendsto_probTvDist_withDensity_of_tendsto_ae {α ι : Type*} [MeasurableSpace α]
    {l : Filter ι} [l.IsCountablyGenerated] (ρ : Measure α) {f : ι → α → ℝ} {g : α → ℝ}
    (hf_int : ∀ᶠ i in l, Integrable (f i) ρ) (hg_int : Integrable g ρ)
    (hf0 : ∀ᶠ i in l, ∀ᵐ x ∂ρ, 0 ≤ f i x) (hg0 : ∀ᵐ x ∂ρ, 0 ≤ g x)
    (hmass : Tendsto (fun i ↦ ∫ x, f i x ∂ρ) l (𝓝 (∫ x, g x ∂ρ)))
    (hae : ∀ᵐ x ∂ρ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f i x))
      (ρ.withDensity fun x ↦ ENNReal.ofReal (g x))) l (𝓝 0) := by
  let posPart : ι → α → ℝ := fun i x ↦ max (g x - f i x) 0
  have hpos_meas : ∀ᶠ i in l, AEStronglyMeasurable (posPart i) ρ :=
    hf_int.mono fun i hi ↦ (hg_int.sub hi).aestronglyMeasurable.sup aestronglyMeasurable_const
  have hpos_bound : ∀ᶠ i in l, ∀ᵐ x ∂ρ, ‖posPart i x‖ ≤ |g x| :=
    hf0.mono fun i hi ↦ hi.mp (hg0.mono fun x hgx hfx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hgx]
      exact max_le (by linarith) hgx)
  have hpos_ae : ∀ᵐ x ∂ρ, Tendsto (fun i ↦ posPart i x) l (𝓝 0) := hae.mono fun x hx ↦ by
    simpa [posPart, sub_self] using
      ((tendsto_const_nhds (x := g x)).sub hx).max (tendsto_const_nhds (x := 0))
  have hpos_lim : Tendsto (fun i ↦ ∫ x, posPart i x ∂ρ) l (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun x ↦ |g x|) hpos_meas
      hpos_bound hg_int.abs hpos_ae
  have hlin : Tendsto (fun i ↦ (1 / 2 : ℝ) *
      (2 * ∫ x, posPart i x ∂ρ + ((∫ x, f i x ∂ρ) - ∫ x, g x ∂ρ))) l (𝓝 0) := by
    simpa [sub_self] using
      ((hpos_lim.const_mul 2).add (hmass.sub_const (∫ x, g x ∂ρ))).const_mul (1 / 2 : ℝ)
  refine hlin.congr' (hf_int.mp (hf0.mono fun i hi0 hi ↦ ?_))
  dsimp only
  rw [probTvDist_withDensity_eq_half_integral_abs_sub ρ hi hg_int hi0 hg0]; congr 1
  have h2_int : Integrable (fun x ↦ 2 * posPart i x) ρ :=
    ((hg_int.sub hi).sup (integrable_zero _ _ _)).const_mul 2
  have hsub_int : Integrable (fun x ↦ f i x - g x) ρ := hi.sub hg_int
  rw [← integral_const_mul, ← integral_sub hi hg_int, ← integral_add h2_int hsub_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [posPart]; rcases le_total (f i x) (g x) with h | h
  · rw [max_eq_left (sub_nonneg.2 h), abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [max_eq_right (sub_nonpos.2 h), abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma probTvDist_gaussianReal_nonneg_one {a : ℝ} (ha : 0 ≤ a) :
    probTvDist (gaussianReal a 1) (gaussianReal 0 1) =
      TauCeti.Real.erf (a / (2 * Real.sqrt 2)) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero a h1, gaussianReal_of_var_ne_zero 0 h1]; simp_rw [gaussianPDF_def]
  rw [probTvDist_withDensity_eq_half_integral_abs_sub volume (integrable_gaussianPDFReal a 1)
    (integrable_gaussianPDFReal 0 1) (Eventually.of_forall (gaussianPDFReal_nonneg a 1))
    (Eventually.of_forall (gaussianPDFReal_nonneg 0 1))]
  have hsub_int : Integrable (fun x ↦ gaussianPDFReal a 1 x - gaussianPDFReal 0 1 x) volume :=
    (integrable_gaussianPDFReal a 1).sub (integrable_gaussianPDFReal 0 1)
  rw [← integral_add_compl (s := Iic (a / 2)) measurableSet_Iic hsub_int.abs]
  have hI₁ : ∫ x in Iic (a / 2), |gaussianPDFReal a 1 x - gaussianPDFReal 0 1 x| =
      (∫ x in Iic (a / 2), gaussianPDFReal 0 1 x) - ∫ x in Iic (a / 2), gaussianPDFReal a 1 x := by
    rw [← integral_sub (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal a 1).integrableOn]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    have hle : gaussianPDFReal a 1 x ≤ gaussianPDFReal 0 1 x := by
      rw [mem_Iic] at hx; rw [gaussianPDFReal_def, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
    rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
  have hI₂ : ∫ x in (Iic (a / 2))ᶜ, |gaussianPDFReal a 1 x - gaussianPDFReal 0 1 x| =
      (∫ x in (Iic (a / 2))ᶜ, gaussianPDFReal a 1 x) -
        ∫ x in (Iic (a / 2))ᶜ, gaussianPDFReal 0 1 x := by
    rw [← integral_sub (integrable_gaussianPDFReal a 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]
    refine setIntegral_congr_fun measurableSet_Iic.compl fun x hx ↦ ?_
    have hle : gaussianPDFReal 0 1 x ≤ gaussianPDFReal a 1 x := by
      rw [mem_compl_iff, mem_Iic, not_le] at hx; rw [gaussianPDFReal_def, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
    exact abs_of_nonneg (sub_nonneg.2 hle)
  have hcompl (m : ℝ) : ∫ x in (Iic (a / 2))ᶜ, gaussianPDFReal m 1 x =
      1 - ∫ x in Iic (a / 2), gaussianPDFReal m 1 x := by
    have h :=
      integral_add_compl (s := Iic (a / 2)) measurableSet_Iic (integrable_gaussianPDFReal m 1)
    rw [integral_gaussianPDFReal_eq_one m h1] at h; linarith
  have hc0 := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 h1 (a / 2)
  have hca := TauCeti.Probability.integral_Iic_gaussianPDFReal a h1 (a / 2)
  rw [hI₁, hI₂, hcompl a, hcompl 0, hc0, hca,
    show (a / 2 - 0) / √(2 * ((1 : ℝ≥0) : ℝ)) = a / (2 * √2) by simp [div_div, mul_comm],
    show (a / 2 - a) / √(2 * ((1 : ℝ≥0) : ℝ)) = -(a / (2 * √2)) by simp; ring,
    TauCeti.Real.erf_neg]
  ring

/-- Error-function formula $\mathrm{d}_{\mathrm{TV}}(\mathcal{N}(\mu, v), \mathcal{N}(0, v))
= \mathrm{erf}\!\left(\frac{|\mu|}{2 \sqrt{2 v}}\right)$ for positive variance $v$. -/
theorem probTvDist_gaussianReal_zero_eq_erf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (gaussianReal μ v) (gaussianReal 0 v) =
      TauCeti.Real.erf (|μ| / (2 * Real.sqrt (2 * (v : ℝ)))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hvar : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) * v = 1 := by
    ext; simp [σ, inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hscale : probTvDist (gaussianReal μ v) (gaussianReal 0 v) =
      probTvDist (gaussianReal (μ / σ) 1) (gaussianReal 0 1) := by
    rw [← probTvDist_map_mul_left (inv_ne_zero hσ_pos.ne'), gaussianReal_map_const_mul,
      gaussianReal_map_const_mul, hvar, mul_zero, inv_mul_eq_div]
  have hsign : probTvDist (gaussianReal (μ / σ) 1) (gaussianReal 0 1) =
      probTvDist (gaussianReal (|μ| / σ) 1) (gaussianReal 0 1) := by
    rcases le_or_gt 0 μ with hμ | hμ
    · rw [abs_of_nonneg hμ]
    · have hneg : probTvDist ((gaussianReal (μ / σ) 1).map (fun x ↦ -x))
          ((gaussianReal 0 1).map (fun x ↦ -x)) =
          probTvDist (gaussianReal (μ / σ) 1) (gaussianReal 0 1) := by
        simpa [neg_one_mul] using probTvDist_map_mul_left (c := -1) (by norm_num)
          (gaussianReal (μ / σ) 1) (gaussianReal 0 1)
      rw [gaussianReal_map_neg, gaussianReal_map_neg, neg_zero, ← neg_div, ← abs_of_neg hμ] at hneg
      exact hneg.symm
  rw [hscale, hsign, probTvDist_gaussianReal_nonneg_one (div_nonneg (abs_nonneg μ) hσ_pos.le)]
  congr 1; rw [Real.sqrt_mul zero_le_two]; dsimp only [σ]; field_simp [hσ_pos.ne']

/-- Gaussian integral formula $\mathrm{d}_{\mathrm{TV}}(\mathcal{N}(\mu, v), \mathcal{N}(0, v))
= \frac{2}{\sqrt{2\pi}} \int_0^{|\mu| / (2\sqrt{v})} e^{-y^2 / 2}\,\mathrm{d}y$ for $v \ne 0$. -/
theorem probTvDist_gaussianReal_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (gaussianReal μ v) (gaussianReal 0 v) =
      (2 / Real.sqrt (2 * Real.pi)) *
        ∫ y in (0 : ℝ)..(|μ| / (2 * Real.sqrt (v : ℝ))), Real.exp (-(y ^ 2) / 2) := by
  rw [probTvDist_gaussianReal_zero_eq_erf μ hv, TauCeti.Real.erf_def]
  have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  simp_rw [show ∀ y : ℝ, Real.exp (-(y ^ 2) / 2) = Real.exp (-((y / Real.sqrt 2) ^ 2)) from
    fun y ↦ by congr 1; rw [div_pow, Real.sq_sqrt zero_le_two, neg_div]]
  rw [intervalIntegral.integral_comp_div (f := fun t : ℝ ↦ Real.exp (-t ^ 2)) hsqrt2, zero_div,
    smul_eq_mul, show (|μ| / (2 * Real.sqrt (v : ℝ))) / Real.sqrt 2 =
      |μ| / (2 * Real.sqrt (2 * (v : ℝ))) by rw [Real.sqrt_mul zero_le_two, div_div]; ring,
    Real.sqrt_mul zero_le_two Real.pi]
  field_simp [hsqrt2, (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Total variation continuity $\mathrm{d}_{\mathrm{TV}}(\mathcal{N}(m_i, v_i),
\mathcal{N}(m_0, v_0)) \to 0$ when $m_i \to m_0$ and $v_i \to v_0$ with $v_0 \ne 0$. -/
theorem tendsto_probTvDist_gaussianReal {ι : Type*} {l : Filter ι}
    {m : ι → ℝ} {m₀ : ℝ} {v : ι → ℝ≥0} {v₀ : ℝ≥0}
    (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 v₀)) (hv₀ : v₀ ≠ 0) :
    Tendsto (fun i ↦ probTvDist (gaussianReal (m i) (v i)) (gaussianReal m₀ v₀)) l (𝓝 0) := by
  have hv₀_pos : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  have hne : ∀ᶠ p : ℝ × ℝ≥0 in 𝓝 (m₀, v₀), p.2 ≠ 0 :=
    (isOpen_ne.preimage continuous_snd).mem_nhds hv₀
  have hpdf_cont (x : ℝ) : Tendsto (fun p : ℝ × ℝ≥0 ↦ gaussianPDFReal p.1 p.2 x) (𝓝 (m₀, v₀))
      (𝓝 (gaussianPDFReal m₀ v₀ x)) := by
    have hrad : ContinuousAt (fun p : ℝ × ℝ≥0 ↦ (√(2 * Real.pi * (p.2 : ℝ)))⁻¹) (m₀, v₀) :=
      ContinuousAt.inv₀ ((Real.continuous_sqrt.comp (continuous_const.mul
        (NNReal.continuous_coe.comp continuous_snd))).continuousAt)
        (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : ContinuousAt (fun p : ℝ × ℝ≥0 ↦
        Real.exp (-(x - p.1) ^ 2 / (2 * (p.2 : ℝ)))) (m₀, v₀) :=
      Real.continuous_exp.continuousAt.comp (ContinuousAt.div
        ((((continuous_const.sub continuous_fst).pow 2).neg).continuousAt)
        ((continuous_const.mul (NNReal.continuous_coe.comp continuous_snd)).continuousAt)
        (by positivity))
    simpa only [gaussianPDFReal_def] using hrad.tendsto.mul hexp.tendsto
  have hmass : Tendsto (fun p : ℝ × ℝ≥0 ↦ ∫ x, gaussianPDFReal p.1 p.2 x) (𝓝 (m₀, v₀))
      (𝓝 (∫ x, gaussianPDFReal m₀ v₀ x)) := by
    rw [integral_gaussianPDFReal_eq_one m₀ hv₀]
    exact tendsto_const_nhds.congr'
      (hne.mono fun p hp ↦ (integral_gaussianPDFReal_eq_one p.1 hp).symm)
  have hscheffe := tendsto_probTvDist_withDensity_of_tendsto_ae (l := 𝓝 (m₀, v₀)) volume
    (Eventually.of_forall fun p ↦ integrable_gaussianPDFReal p.1 p.2)
    (integrable_gaussianPDFReal m₀ v₀)
    (Eventually.of_forall fun p ↦ Eventually.of_forall (gaussianPDFReal_nonneg p.1 p.2))
    (Eventually.of_forall (gaussianPDFReal_nonneg m₀ v₀)) hmass (Eventually.of_forall hpdf_cont)
  have hcore : Tendsto (fun p : ℝ × ℝ≥0 ↦ probTvDist (gaussianReal p.1 p.2) (gaussianReal m₀ v₀))
      (𝓝 (m₀, v₀)) (𝓝 0) := hscheffe.congr' (hne.mono fun p hp ↦ by
    dsimp only
    rw [gaussianReal_of_var_ne_zero p.1 hp, gaussianReal_of_var_ne_zero m₀ hv₀]
    simp_rw [gaussianPDF_def])
  simpa only [Function.comp_def] using hcore.comp (hm.prodMk_nhds hv)

/-- Wasserstein-$p$ continuity $\mathcal{W}_p(\mathcal{N}(m_i, v_i), \mathcal{N}(m_0, v_0)) \to 0$
for $p \ge 1$ whenever $m_i \to m_0$ and $v_i \to v_0$ in $\mathbb{R}_{\ge 0}$. -/
theorem tendsto_wassersteinDist_gaussianReal {ι : Type*} {l : Filter ι} {p : ℝ} (hp : 1 ≤ p)
    {m : ι → ℝ} {m₀ : ℝ} {v : ι → ℝ≥0} {v₀ : ℝ≥0}
    (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ wassersteinDist p (gaussianReal (m i) (v i)) (gaussianReal m₀ v₀)) l
      (𝓝 0) := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one hp)).ne'
  have hZ : MemLp (id : ℝ → ℝ) q (gaussianReal 0 1) :=
    IsGaussian.memLp_id (gaussianReal 0 1) q ENNReal.ofReal_ne_top
  have hrep (μ : ℝ) (w : ℝ≥0) :
      gaussianReal μ w = (gaussianReal 0 1).map (fun z : ℝ ↦ μ + Real.sqrt (w : ℝ) * z) := by
    have hvar : NNReal.mk (Real.sqrt (w : ℝ) ^ 2) (sq_nonneg _) * 1 = w := by
      ext; simp [Real.sq_sqrt (NNReal.coe_nonneg w)]
    have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 μ (Real.sqrt (w : ℝ))
    simp only [mul_zero, add_zero, hvar] at h; exact h.symm
  have hbound (i : ι) : wassersteinDist p (gaussianReal (m i) (v i)) (gaussianReal m₀ v₀) ≤
      |m i - m₀| + |Real.sqrt (v i : ℝ) - Real.sqrt (v₀ : ℝ)| *
        (eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1)).toReal := by
    rw [hrep (m i) (v i), hrep m₀ v₀, wassersteinDist_def]
    set a := m i - m₀; set b := Real.sqrt (v i : ℝ) - Real.sqrt (v₀ : ℝ)
    have hpt : ∀ᵐ z ∂gaussianReal 0 1, ‖b * z‖₊ ≤ (|b|).toNNReal * ‖id z‖₊ :=
      Eventually.of_forall fun z ↦ by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg b)]; simp
    have hbeLp : eLpNorm (fun z : ℝ ↦ b * z) q (gaussianReal 0 1) ≤
        ENNReal.ofReal |b| * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
      simpa [ENNReal.ofReal, ENNReal.smul_def] using
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (f := fun z : ℝ ↦ b * z) (g := id)
          (by fun_prop) hpt q
    have hed : TauCeti.wassersteinEDist q
        ((gaussianReal 0 1).map fun z : ℝ ↦ m i + Real.sqrt (v i : ℝ) * z)
        ((gaussianReal 0 1).map fun z : ℝ ↦ m₀ + Real.sqrt (v₀ : ℝ) * z) ≤
        ENNReal.ofReal |a| + ENNReal.ofReal |b| * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
      refine (wassersteinEDist_map_same_le_eLpNorm q (gaussianReal 0 1) (by fun_prop)
        (by fun_prop)).trans ?_
      rw [show (fun z : ℝ ↦ (m i + Real.sqrt (v i : ℝ) * z) - (m₀ + Real.sqrt (v₀ : ℝ) * z)) =
        ((fun _ : ℝ ↦ a) + fun z : ℝ ↦ b * z) from funext fun z ↦ by dsimp [a, b]; ring]
      refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
      rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
        mul_one, Real.eNorm_eq_ofReal_abs]
      exact add_le_add le_rfl hbeLp
    have hmul_fin : ENNReal.ofReal |b| * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ.eLpNorm_ne_top
    have ha_fin : ENNReal.ofReal |a| ≠ ∞ := ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_add ha_fin hmul_fin, ENNReal.toReal_mul, abs_nonneg] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha_fin, hmul_fin⟩) hed
  have hlim_m : Tendsto (fun i ↦ |m i - m₀|) l (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp hm
  have hlim_v : Tendsto (fun i ↦ |Real.sqrt (v i : ℝ) - Real.sqrt (v₀ : ℝ)|) l (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp
      (((Real.continuous_sqrt.comp NNReal.continuous_coe).tendsto v₀).comp hv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim_m.add (hlim_v.mul_const _)) (fun _ ↦ wassersteinDist_nonneg _ _ _) hbound

/-- Stability of positive definiteness under convergence of symmetric matrices: if $S_i \to S_0$
entrywise with $S_i$ eventually symmetric and $S_0$ positive definite, then $S_i$ is eventually
positive definite. -/
theorem eventually_posDef_of_tendsto {m : ℕ} {ι : Type*} {l : Filter ι}
    {S : ι → Matrix (Fin m) (Fin m) ℝ} {S₀ : Matrix (Fin m) (Fin m) ℝ}
    (hS : Tendsto S l (𝓝 S₀)) (hsym : ∀ᶠ i in l, (S i).IsSymm) (hS₀ : S₀.PosDef) :
    ∀ᶠ i in l, (S i).PosDef := by
  have hopen := TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin m) (𝕜 := ℝ)
  filter_upwards [hsym, hS.eventually (hopen.mem_nhds fun x hx ↦ hS₀.re_dotProduct_pos hx)]
    with i hsym_i hpos_i
  have hHerm : (S i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym_i
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ by simpa using hpos_i x hx

private lemma integrable_and_integral_multivariateGaussianPDFReal {m : ℕ}
    (μ : EuclideanSpace ℝ (Fin m)) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume ∧
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ S x = 1 := by
  have hnn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      0 ≤ TauCeti.Probability.multivariateGaussianPDFReal μ S x :=
    Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S)
  have hl1 : ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S x) = 1 := by
    have hu : multivariateGaussian μ S univ = 1 := measure_univ
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using hu
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable,
     by rw [hasFiniteIntegral_iff_ofReal hnn, hl1]; exact ENNReal.one_lt_top⟩
  refine ⟨hint, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hl1] at h; exact ENNReal.ofReal_eq_one.mp h

/-- Total variation continuity $\mathrm{d}_{\mathrm{TV}}(\mathcal{N}(\mu_i, S_i),
\mathcal{N}(\mu_0, S_0)) \to 0$ on $\mathbb{R}^m$ when $\mu_i \to \mu_0$, $S_i \to S_0$ with
$S_i$ eventually symmetric, and $S_0$ is positive definite. -/
theorem tendsto_probTvDist_multivariateGaussian {m : ℕ} {ι : Type*} {l : Filter ι}
    {μ : ι → EuclideanSpace ℝ (Fin m)} {μ₀ : EuclideanSpace ℝ (Fin m)}
    {S : ι → Matrix (Fin m) (Fin m) ℝ} {S₀ : Matrix (Fin m) (Fin m) ℝ}
    (hμ : Tendsto μ l (𝓝 μ₀)) (hS : Tendsto S l (𝓝 S₀))
    (hsym : ∀ᶠ i in l, (S i).IsSymm) (hS₀ : S₀.PosDef) :
    Tendsto (fun i ↦ probTvDist (multivariateGaussian (μ i) (S i))
      (multivariateGaussian μ₀ S₀)) l (𝓝 0) := by
  let PType := EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ
  have : FirstCountableTopology PType :=
    inferInstanceAs (FirstCountableTopology (EuclideanSpace ℝ (Fin m) × (Fin m → Fin m → ℝ)))
  set l' := 𝓝[{p : PType | p.2.PosDef}] (μ₀, S₀)
  have hdet₀ : 0 < S₀.det := hS₀.det_pos
  have hpdf_cont (x : EuclideanSpace ℝ (Fin m)) :
      Tendsto (fun p : PType ↦ TauCeti.Probability.multivariateGaussianPDFReal p.1 p.2 x) l'
        (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hdet : Tendsto (fun p : PType ↦ p.2.det ^ (-(1 : ℝ) / 2)) (𝓝 (μ₀, S₀))
        (𝓝 (S₀.det ^ (-(1 : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const S₀.det _ (Or.inl hdet₀.ne')).tendsto.comp
        (((continuous_snd (X := EuclideanSpace ℝ (Fin m))).matrix_det).tendsto (μ₀, S₀))
    have hinv : ContinuousAt (fun p : PType ↦ p.2⁻¹) (μ₀, S₀) :=
      ((continuous_snd (X := EuclideanSpace ℝ (Fin m))).continuousAt (x := (μ₀, S₀))).matrix_inv
        hdet₀.ne'
    have hlin : ContinuousAt (fun p : PType ↦
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) p.2⁻¹ (x - p.1)) (μ₀, S₀) :=
      ((Matrix.continuous_toEuclideanCLM (ι := Fin m) (𝕜 := ℝ)).continuousAt.comp hinv).clm_apply
        ((continuous_const.sub continuous_fst).continuousAt (x := (μ₀, S₀)))
    have hexp : ContinuousAt (fun p : PType ↦
        Real.exp (-⟪x - p.1, (p.2⁻¹).toEuclideanLin (x - p.1)⟫ / 2)) (μ₀, S₀) :=
      Real.continuous_exp.continuousAt.comp
        (((((continuous_const.sub continuous_fst).continuousAt (x := (μ₀, S₀))).inner
          hlin).neg).div_const 2)
    simpa only [TauCeti.Probability.multivariateGaussianPDFReal_def] using
      (tendsto_const_nhds.mul hdet).mul hexp.tendsto
  obtain ⟨hg_int, hg_mass⟩ := integrable_and_integral_multivariateGaussianPDFReal μ₀ hS₀
  have hf_int : ∀ᶠ p in l',
      Integrable (TauCeti.Probability.multivariateGaussianPDFReal p.1 p.2) volume :=
    Filter.Eventually.mono self_mem_nhdsWithin fun p hp ↦
      (integrable_and_integral_multivariateGaussianPDFReal p.1 hp).1
  have hmass : Tendsto (fun p : PType ↦
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal p.1 p.2 x) l'
      (𝓝 (∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ x)) := by
    rw [hg_mass]
    exact tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun p hp ↦
      (integrable_and_integral_multivariateGaussianPDFReal p.1 hp).2.symm)
  have hscheffe := tendsto_probTvDist_withDensity_of_tendsto_ae (l := l') volume hf_int hg_int
    (Eventually.of_forall fun p ↦ Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg p.1 p.2))
    (Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₀ S₀))
    hmass (Eventually.of_forall hpdf_cont)
  have hcore : Tendsto (fun p : PType ↦
      probTvDist (multivariateGaussian p.1 p.2) (multivariateGaussian μ₀ S₀)) l' (𝓝 0) :=
    hscheffe.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun p hp ↦ by
      dsimp only
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hp p.1,
        TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ μ₀]
      simp_rw [TauCeti.Probability.multivariateGaussianPDF_def])
  simpa only [Function.comp_def] using hcore.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hμ.prodMk_nhds hS, eventually_posDef_of_tendsto hS hsym hS₀⟩)

open scoped Matrix.Norms.L2Operator in
private lemma tendsto_cfc_sqrt_of_posSemidef {m : ℕ} {ι : Type*} {l : Filter ι}
    {S : ι → Matrix (Fin m) (Fin m) ℝ} {S₀ : Matrix (Fin m) (Fin m) ℝ}
    (hS : Tendsto S l (𝓝 S₀)) (hS_psd : ∀ᶠ i in l, (S i).PosSemidef) (hS₀ : S₀.PosSemidef) :
    Tendsto (fun i ↦ CFC.sqrt (S i)) l (𝓝 (CFC.sqrt S₀)) := by
  have hcont : ContinuousOn (CFC.sqrt : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ)
      {A | 0 ≤ A} := CFC.continuousOn_sqrt
  exact (hcont.continuousWithinAt (Matrix.nonneg_iff_posSemidef.2 hS₀)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hS, hS_psd.mono fun _ hi ↦ Matrix.nonneg_iff_posSemidef.2 hi⟩)

/-- Wasserstein-$p$ continuity $\mathcal{W}_p(\mathcal{N}(\mu_i, S_i),
\mathcal{N}(\mu_0, S_0)) \to 0$ on $\mathbb{R}^m$ for $p \ge 1$ whenever $\mu_i \to \mu_0$ and
$S_i \to S_0$ within the positive-semidefinite cone (including degenerate limits). -/
theorem tendsto_wassersteinDist_multivariateGaussian {m : ℕ} {ι : Type*} {l : Filter ι}
    {p : ℝ} (hp : 1 ≤ p)
    {μ : ι → EuclideanSpace ℝ (Fin m)} {μ₀ : EuclideanSpace ℝ (Fin m)}
    {S : ι → Matrix (Fin m) (Fin m) ℝ} {S₀ : Matrix (Fin m) (Fin m) ℝ}
    (hμ : Tendsto μ l (𝓝 μ₀)) (hS : Tendsto S l (𝓝 S₀))
    (hS_psd : ∀ᶠ i in l, (S i).PosSemidef) (hS₀ : S₀.PosSemidef) :
    Tendsto (fun i ↦ wassersteinDist p (multivariateGaussian (μ i) (S i))
      (multivariateGaussian μ₀ S₀)) l (𝓝 0) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  have hZ : MemLp (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (ENNReal.ofReal p) γ := IsGaussian.memLp_id γ (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hrep (v : EuclideanSpace ℝ (Fin m)) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
      multivariateGaussian v A = γ.map
        (fun x ↦ v + Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (CFC.sqrt A) x) := by
    have hv := TauCeti.Probability.map_add_smul_multivariateGaussian 0 hA v 1
    simp only [smul_zero, add_zero, one_pow, one_smul] at hv
    rw [← hv, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt A,
      Measure.map_map (measurable_const_add v) (by fun_prop)]
    rfl
  have hbound : ∀ᶠ i in l, wassersteinDist p (multivariateGaussian (μ i) (S i))
      (multivariateGaussian μ₀ S₀) ≤
      ‖μ i - μ₀‖ + Real.sqrt (∑ j : Fin m, ∑ k : Fin m,
        ((CFC.sqrt (S i) - CFC.sqrt S₀) j k) ^ 2) * (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p) := by
    filter_upwards [hS_psd] with i hi
    rw [hrep (μ i) hi, hrep μ₀ hS₀, ← rvWassersteinDist_def]
    exact rvWassersteinDist_const_add_matrix_le hp γ hZ (μ i) μ₀ (CFC.sqrt (S i)) (CFC.sqrt S₀)
  have hfrob : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦
      Real.sqrt (∑ j : Fin m, ∑ k : Fin m, ((A - CFC.sqrt S₀) j k) ^ 2)) := by fun_prop
  have hlim_F : Tendsto (fun i ↦ Real.sqrt (∑ j : Fin m, ∑ k : Fin m,
      ((CFC.sqrt (S i) - CFC.sqrt S₀) j k) ^ 2)) l (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero] using
      (hfrob.tendsto (CFC.sqrt S₀)).comp (tendsto_cfc_sqrt_of_posSemidef hS hS_psd hS₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hμ).add (hlim_F.mul_const _))
    (Eventually.of_forall fun _ ↦ wassersteinDist_nonneg _ _ _) hbound

end ScheffeAndGaussian

end Papers.arxiv_2502_07911

end
