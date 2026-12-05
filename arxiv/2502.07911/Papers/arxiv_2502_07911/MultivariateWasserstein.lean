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

public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.DistanceProperties
public import Papers.arxiv_2502_07911.HartmanGrobman
public import Papers.arxiv_2502_07911.MultivariateCutoff

import PaperLib.Analysis.ODE.Observability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Wasserstein Cut-Off Phenomenon

This module establishes the multivariate window cut-off and profile cut-off theorems in
Wasserstein-$p$ distance ($p \ge 1$) for general linear processes in law (`arXiv:2502.07911v1`,
Section 3.2), together with a joint $m = 2$ damped harmonic oscillator witness satisfying both
total variation and Wasserstein-$p$ profile cut-off under standard Lean axioms.

## Main declarations

- **Wasserstein-$p$ discrepancy and perturbation bounds**: `multivariateWpDiscrepancy`,
  `multivariateWpDiscrepancy_def`, `multivariateWpDiscrepancy_eq_drift_add_noise`,
  `abs_multivariateWpDiscrepancy_sub_drift_shift_le`,
  `abs_rvWassersteinDist_mode_shift_sub_drift_shift_le`,
  `liminf_and_limsup_multivariateWpDiscrepancy_eq_mode_shift`.
- **Multivariate Wasserstein-$p$ cut-off**: `window_cutoff_wasserstein`,
  `setOf_mapClusterPt_multivariateWpDiscrepancy`, `profile_cutoff_wasserstein_iff`,
  `multivariateWpCutoffCurve_eq`, `hasProfileCutoff_multivariate_wasserstein`.
- **Planar damped harmonic oscillator joint witness**:
  `exists_fin_two_cutoff_tv_and_wasserstein`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`):
- Subsection 3.2 (`\label{th:Wageneral}`,
  lines 566–637): `multivariateWpDiscrepancy`, `window_cutoff_wasserstein`,
  `profile_cutoff_wasserstein_iff`, `multivariateWpCutoffCurve_eq`.

## Formalization Notes

- In Theorem 3.5 (`foup_arxiv.tex`, line 582), fixed-shift ratio convergence is strengthened to
  `IsAsymptoticCutoffScale σ` so equation (A.11) holds along `t^cut_ε + r w_ε ~ t*_ε`.
- In Theorem 3.5 (`foup_arxiv.tex`, line 601), the left-tail limit as $r \to -\infty$ is
  `Filter.atTop` ($+\infty$) rather than $1$.
- Unlike total variation (Section 3.1), shift continuity of $\mathcal{W}_p(v + Z, Z) = \|v\|$
  requires no absolute continuity assumption on the limiting law of $Z$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Multivariate Wasserstein Discrepancy and Perturbation Bounds -/

section MultivariateWasserstein

variable {m : ℕ} {ΩX ΩS ΩZ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩS] [MeasurableSpace ΩZ]

private lemma nhdsGT_zero_neBot : (𝓝[>] (0 : ℝ)).NeBot :=
  nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩

/-- Rescaled multivariate Wasserstein-$p$ discrepancy
$\mathcal{W}_p(X^\varepsilon_t / (\varepsilon \sigma_t), Z)$ (`foup_arxiv.tex`, lines 587–591,
619–620). -/
def multivariateWpDiscrepancy (p : ℝ) (PX : Measure ΩX)
    (X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m))
    (PZ : Measure ΩZ) (Z : ΩZ → EuclideanSpace ℝ (Fin m)) (σ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  rvWassersteinDist p PX (fun ω ↦ (ε * σ t)⁻¹ • X ε t ω) PZ Z

theorem multivariateWpDiscrepancy_def (p : ℝ) (PX : Measure ΩX)
    (X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m))
    (PZ : Measure ΩZ) (Z : ΩZ → EuclideanSpace ℝ (Fin m)) (σ : ℝ → ℝ) (ε t : ℝ) :
    multivariateWpDiscrepancy p PX X PZ Z σ ε t =
      rvWassersteinDist p PX (fun ω ↦ (ε * σ t)⁻¹ • X ε t ω) PZ Z := by rfl

/-- Linear-law rewriting $\mathcal{W}_p(X^\varepsilon_t / (\varepsilon \sigma_t), Z)
= \mathcal{W}_p((\varepsilon \sigma_t)^{-1} e^{-\Lambda t} x + \sigma_t^{-1} S_t, Z)$. -/
theorem multivariateWpDiscrepancy_eq_drift_add_noise {p : ℝ} {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {PX : Measure ΩX}
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {PS : Measure ΩS}
    {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)} {PZ : Measure ΩZ}
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} {σ : ℝ → ℝ}
    (hLaw : HasLinearProcessLaw Λ x PX X PS S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hX : AEMeasurable (X ε t) PX) (hS : AEMeasurable (S t) PS) :
    multivariateWpDiscrepancy p PX X PZ Z σ ε t =
      rvWassersteinDist p PS
        (fun ω ↦ (ε * σ t)⁻¹ • linearDriftFlow Λ t x + (σ t)⁻¹ • S t ω) PZ Z := by
  rw [multivariateWpDiscrepancy_def]
  exact rvWassersteinDist_congr_law (map_rescaled_linear_process hLaw hε ht hX hS) rfl

/-- Triangle-inequality reduction bounding the discrepancy between the rescaled process and the
shifted limiting random vector by $\mathcal{W}_p(\sigma_t^{-1} S_t, Z)$ for $p \ge 1$. -/
theorem abs_multivariateWpDiscrepancy_sub_drift_shift_le {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)} {PX : Measure ΩX}
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {PS : Measure ΩS} [IsProbabilityMeasure PS]
    {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)} {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} {σ : ℝ → ℝ}
    (hLaw : HasLinearProcessLaw Λ x PX X PS S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hX : AEMeasurable (X ε t) PX) (hS_lp : MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) :
    |multivariateWpDiscrepancy p PX X PZ Z σ ε t -
      rvWassersteinDist p PZ (fun ω ↦ (ε * σ t)⁻¹ • linearDriftFlow Λ t x + Z ω) PZ Z| ≤
      rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z := by
  have hS := hS_lp.aestronglyMeasurable.aemeasurable
  have hZ := hZ_lp.aestronglyMeasurable.aemeasurable
  rw [multivariateWpDiscrepancy_eq_drift_add_noise hLaw hε ht hX hS]
  set v := (ε * σ t)⁻¹ • linearDriftFlow Λ t x
  have hSm : AEMeasurable (fun ω ↦ (σ t)⁻¹ • S t ω) PS :=
    (measurable_const_smul (σ t)⁻¹).comp_aemeasurable hS
  have hvS_lp : MemLp (fun ω ↦ v + (σ t)⁻¹ • S t ω) (ENNReal.ofReal p) PS :=
    (memLp_const v).add (hS_lp.const_smul (σ t)⁻¹)
  have hvZ_lp : MemLp (fun ω ↦ v + Z ω) (ENNReal.ofReal p) PZ :=
    (memLp_const v).add hZ_lp
  have hshift : rvWassersteinDist p PS (fun ω ↦ v + (σ t)⁻¹ • S t ω) PZ (fun ω ↦ v + Z ω) =
      rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z := by
    rw [rvWassersteinDist_const_add p hSm hZ v v, sub_self]; simp
  have hup := rvWassersteinDist_triangle hp PS hvS_lp PZ hvZ_lp PZ hZ_lp
  have hlo := rvWassersteinDist_triangle hp PZ hvZ_lp PS hvS_lp PZ hZ_lp
  rw [hshift] at hup
  rw [rvWassersteinDist_comm p PZ (fun ω ↦ v + Z ω) PS, hshift] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact Euclidean norm perturbation bound replacing the drift shift
$(\varepsilon \sigma_t)^{-1} e^{-\Lambda t} x$ by the scaled oscillatory mode vector for
$p \ge 1$. -/
theorem abs_rvWassersteinDist_mode_shift_sub_drift_shift_le {p : ℝ} (hp : 1 ≤ p)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (PZ : Measure ΩZ) [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    (hZ : AEMeasurable Z PZ) (σ : ℝ → ℝ) (ε t : ℝ) :
    |rvWassersteinDist p PZ (fun ω ↦
        (t ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * t) / (ε * σ t)) •
          hartmanTrajectory Λ x t + Z ω) PZ Z -
      rvWassersteinDist p PZ (fun ω ↦ (ε * σ t)⁻¹ • linearDriftFlow Λ t x + Z ω) PZ Z| ≤
      ‖(ε * σ t)⁻¹ • linearDriftFlow Λ t x -
        (t ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * t) / (ε * σ t)) •
          hartmanTrajectory Λ x t‖ := by
  rw [rvWassersteinDist_const_add_self hp hZ, rvWassersteinDist_const_add_self hp hZ,
    abs_sub_comm]
  exact abs_norm_sub_norm_le _ _

private lemma tendsto_abs_multivariateWp_sub_mode_shift {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let tf := fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε
    let q := fun ε ↦ tf ε ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * tf ε) /
      (ε * σ (tf ε))
    Tendsto (fun ε ↦
      |multivariateWpDiscrepancy p PX X PZ Z σ ε (tf ε) -
        rvWassersteinDist p PZ (fun ω ↦ q ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro tf q
  have hZ_meas := hZ_lp.aestronglyMeasurable.aemeasurable
  have htf_top : Tendsto tf (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r
  have hsum_lim : Tendsto (fun ε ↦
      rvWassersteinDist p PS (fun ω ↦ (σ (tf ε))⁻¹ • S (tf ε) ω) PZ Z +
      ‖(ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x -
        q ε • hartmanTrajectory Λ x (tf ε)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hS.comp htf_top).add (tendsto_drift_sub_mode_norm_zero hΛ hx hσ hw r)
    rw [add_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum_lim
  filter_upwards [self_mem_nhdsWithin, htf_top.eventually_ge_atTop (0 : ℝ)] with ε hε htf0
  have h1 := abs_multivariateWpDiscrepancy_sub_drift_shift_le hp (σ := σ) hLaw hε htf0
    (hX ε hε (tf ε) htf0) (hS_lp (tf ε) htf0) hZ_lp
  have h2 := abs_rvWassersteinDist_mode_shift_sub_drift_shift_le hp Λ x PZ hZ_meas σ ε (tf ε)
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

private lemma eventually_mem_Icc_mode_shift_wp {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    (hZ_meas : AEMeasurable Z PZ) {σ wF : ℝ → ℝ} {w : ℝ}
    (hσ : IsAsymptoticCutoffScale σ) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let tf := fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε
    let q := fun ε ↦ tf ε ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * tf ε) /
      (ε * σ (tf ε))
    ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rvWassersteinDist p PZ (fun ω ↦ q ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z ∈
        Icc 0 B := by
  intro tf q
  let ρ : ℝ := (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
    Real.exp (-hartmanRate Λ x * r * w)
  obtain ⟨_, B₀, _, _, hB₀⟩ := exists_pos_bounds_hartmanTrajectory hΛ hx
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 ρ) :=
    tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r
  refine ⟨(|ρ| + 1) * B₀, ?_⟩
  filter_upwards [hq.eventually (Metric.ball_mem_nhds ρ zero_lt_one)] with ε hq_ball
  rw [Real.dist_eq] at hq_ball
  have hq_abs : |q ε| ≤ |ρ| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (q ε) ρ]
  rw [mem_Icc, rvWassersteinDist_const_add_self hp hZ_meas, norm_smul, Real.norm_eq_abs]
  exact ⟨mul_nonneg (abs_nonneg _) (norm_nonneg _),
    mul_le_mul hq_abs (hB₀ (tf ε)).2 (norm_nonneg _) (by positivity)⟩

private lemma eventually_mem_Icc_multivariateWpDiscrepancy {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      multivariateWpDiscrepancy p PX X PZ Z σ ε
        (multivariateCutoffTime Λ x σ ε + r * wF ε) ∈ Icc 0 M := by
  have hZ_meas := hZ_lp.aestronglyMeasurable.aemeasurable
  obtain ⟨B, hB⟩ := eventually_mem_Icc_mode_shift_wp hp hΛ hx hZ_meas hσ hw r
  have hdiff := tendsto_abs_multivariateWp_sub_mode_shift hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw r
  refine ⟨B + 1, ?_⟩
  filter_upwards [hB, hdiff.eventually (gt_mem_nhds zero_lt_one)] with ε hεB hεd
  refine ⟨rvWassersteinDist_nonneg _ _ _ _ _, ?_⟩
  have h1 := (abs_lt.mp hεd).2
  have h2 := hεB.2
  linarith

/-- Reduction of `liminf` and `limsup` along $t_\varepsilon = t^{\mathsf{cut}}_\varepsilon
+ r w_\varepsilon$ to the oscillatory mode shift $v_\varepsilon(t_\varepsilon; x) + Z$. -/
theorem liminf_and_limsup_multivariateWpDiscrepancy_eq_mode_shift {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let tf := fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε
    let q := fun ε ↦ tf ε ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * tf ε) /
      (ε * σ (tf ε))
    Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε (tf ε)) (𝓝[>] (0 : ℝ)) =
      Filter.liminf (fun ε ↦
        rvWassersteinDist p PZ (fun ω ↦ q ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z)
        (𝓝[>] (0 : ℝ)) ∧
    Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε (tf ε)) (𝓝[>] (0 : ℝ)) =
      Filter.limsup (fun ε ↦
        rvWassersteinDist p PZ (fun ω ↦ q ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z)
        (𝓝[>] (0 : ℝ)) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_zero_neBot
  intro tf q
  have hZ_meas := hZ_lp.aestronglyMeasurable.aemeasurable
  have hdiff := tendsto_abs_multivariateWp_sub_mode_shift hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw r
  obtain ⟨M₁, hIcc₁⟩ := eventually_mem_Icc_multivariateWpDiscrepancy hp hΛ hx hX hS_lp hZ_lp hσ
    hLaw hS hw r
  obtain ⟨M₂, hIcc₂⟩ := eventually_mem_Icc_mode_shift_wp hp hΛ hx hZ_meas hσ hw r
  exact liminf_and_limsup_eq_of_tendsto_abs_sub
    (hIcc₁.mono fun _ h ↦ ⟨h.1, h.2.trans (le_max_left M₁ M₂)⟩)
    (hIcc₂.mono fun _ h ↦ ⟨h.1, h.2.trans (le_max_right M₁ M₂)⟩) hdiff

end MultivariateWasserstein

/-! ### 2. Window and Profile Cut-Off in Wasserstein Distance (Theorems 3.5, 3.6, Remark 3.7) -/

section CutoffTheorems

variable {m : ℕ} {ΩX ΩS ΩZ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩS] [MeasurableSpace ΩZ]

/-- Window cut-off convergence in the Wasserstein-$p$ distance ($p \ge 1$, `foup_arxiv.tex`,
Theorem 3.5): no absolute continuity assumption on $Z$ is required, and
the left-tail limit as $r \to -\infty$ diverges to $+\infty$ (`Filter.atTop`). -/
theorem window_cutoff_wasserstein {p : ℝ} (hp : 1 ≤ p) {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vHat‖)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
      (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot atTop ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
      (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) := by
  have hZ_meas := hZ_lp.aestronglyMeasurable.aemeasurable
  have hlam_pos := hartmanRate_pos hΛ hx
  have hzpow_pos : 0 < (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) := zpow_pos hlam_pos _
  have hΦ_cont : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦
      rvWassersteinDist p PZ (fun ω ↦ u + Z ω) PZ Z :=
    continuous_norm.congr fun u ↦ (rvWassersteinDist_const_add_self hp hZ_meas u).symm
  have hnorm_eq (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
      rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w)) • v + Z ω) PZ Z =
        (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w) * ‖v‖ := by
    rw [rvWassersteinDist_const_add_self hp hZ_meas, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hzpow_pos.le (Real.exp_nonneg _))]
  have hrep : ∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z =
          (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w) * ‖vHat‖) := fun r ↦ by
    obtain ⟨hinf_eq, hsup_eq⟩ := liminf_and_limsup_multivariateWpDiscrepancy_eq_mode_shift
      hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw r
    obtain ⟨M, hIcc⟩ := eventually_mem_Icc_mode_shift_wp hp hΛ hx hZ_meas hσ hw r
    obtain ⟨⟨vC, hvC, hC⟩, ⟨vH, hvH, hH⟩⟩ := exists_liminf_and_limsup_eq_in_omegaSet hΛ hx
      (tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r)
      (tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r) hΦ_cont hIcc
    exact ⟨⟨vC, hvC, hinf_eq.trans hC, hnorm_eq r vC⟩,
      ⟨vH, hvH, hsup_eq.trans hH, hnorm_eq r vH⟩⟩
  obtain ⟨c, B, hc, _, hbounds⟩ := exists_pos_bounds_hartmanOmegaSet hΛ hx
  refine ⟨hrep, ?_, ?_⟩
  · choose vCheck hvCheck hvCheck_eq hvCheck_norm using fun r ↦ (hrep r).1
    refine tendsto_atTop_mono (fun r ↦ ?_)
      ((tendsto_exp_neg_rate_atBot hlam_pos hw_pos).const_mul_atTop (mul_pos hzpow_pos hc))
    rw [hvCheck_eq r, hvCheck_norm r]
    have hv_ge := (hbounds (vCheck r) (hvCheck r)).1
    nlinarith [mul_pos hzpow_pos (Real.exp_pos (-hartmanRate Λ x * r * w))]
  · choose vHat hvHat hvHat_eq hvHat_norm using fun r ↦ (hrep r).2
    have htop_lim : Tendsto (fun r : ℝ ↦
        ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) * B) *
          Real.exp (-hartmanRate Λ x * r * w)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_exp_neg_rate_atTop hlam_pos hw_pos).const_mul
        ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) * B)
    refine squeeze_zero (fun r ↦ ?_) (fun r ↦ ?_) htop_lim
    · rw [hvHat_eq r, hvHat_norm r]
      exact mul_nonneg (mul_nonneg hzpow_pos.le (Real.exp_nonneg _)) (norm_nonneg _)
    · rw [hvHat_eq r, hvHat_norm r]
      have hv_le := (hbounds (vHat r) (hvHat r)).2
      nlinarith [mul_pos hzpow_pos (Real.exp_pos (-hartmanRate Λ x * r * w))]

/-- Exact cluster-point set equality in Wasserstein-$p$ along $t^{\mathsf{cut}}_\varepsilon
+ r w_\varepsilon$ when the window time map is continuous on $(0, \delta)$. -/
theorem setOf_mapClusterPt_multivariateWpDiscrepancy {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w δ : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (hδ : 0 < δ)
    (htf_cont : ∀ r : ℝ,
      ContinuousOn (fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε) (Ioo 0 δ))
    (r : ℝ) :
    {y : ℝ | MapClusterPt y (𝓝[>] (0 : ℝ))
      (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
        (multivariateCutoffTime Λ x σ ε + r * wF ε))} =
      (fun v ↦ rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w)) • v + Z ω) PZ Z) '' hartmanOmegaSet Λ x := by
  have hZ_meas := hZ_lp.aestronglyMeasurable.aemeasurable
  have hdiff := tendsto_abs_multivariateWp_sub_mode_shift hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw r
  have hΦ_cont : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦
      rvWassersteinDist p PZ (fun ω ↦ u + Z ω) PZ Z :=
    continuous_norm.congr fun u ↦ (rvWassersteinDist_const_add_self hp hZ_meas u).symm
  ext y; rw [mem_ofPred_eq, mapClusterPt_congr_of_tendsto_abs_sub hdiff, mem_image]
  refine ⟨fun hy ↦ exists_mem_omegaLimitSet_eq_of_mapClusterPt hΛ hx
      (tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r)
      (tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r) hΦ_cont hy,
    fun ⟨v, hv, hveq⟩ ↦ hveq ▸ mapClusterPt_of_mem_omegaLimitSet_of_continuousOn hδ
      (tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r) (htf_cont r)
      (tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r) hΦ_cont hv⟩

/-- Norm-image form of `setOf_mapClusterPt_multivariateWpDiscrepancy`. -/
theorem setOf_mapClusterPt_multivariateWpDiscrepancy_eq_norm {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w δ : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (hδ : 0 < δ)
    (htf_cont : ∀ r : ℝ,
      ContinuousOn (fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε) (Ioo 0 δ))
    (r : ℝ) :
    {y : ℝ | MapClusterPt y (𝓝[>] (0 : ℝ))
      (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
        (multivariateCutoffTime Λ x σ ε + r * wF ε))} =
      (fun v ↦ (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w) * ‖v‖) '' hartmanOmegaSet Λ x := by
  rw [setOf_mapClusterPt_multivariateWpDiscrepancy hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw hδ
    htf_cont r]
  have hZ_meas := hZ_lp.aestronglyMeasurable.aemeasurable
  have hzpow_nn : 0 ≤ (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) :=
    zpow_nonneg (hartmanRate_nonneg Λ x) _
  ext y
  simp only [mem_image]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [rvWassersteinDist_const_add_self hp hZ_meas, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hzpow_nn (Real.exp_nonneg _))]

/-- Exact exponential evaluation of the Wasserstein-$p$ profile limit (`foup_arxiv.tex`,
Remark 3.7). -/
theorem multivariateWpCutoffCurve_eq {p : ℝ} (hp : 1 ≤ p) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (PZ : Measure ΩZ) [IsProbabilityMeasure PZ]
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} (hZ_meas : AEMeasurable Z PZ) (w : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w)) • v + Z ω) PZ Z =
      (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w) * ‖v‖ := by
  rw [rvWassersteinDist_const_add_self hp hZ_meas, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (hartmanRate_nonneg Λ x) _) (Real.exp_nonneg _))]

/-- Profile cut-off characterization in the Wasserstein-$p$ distance ($p \ge 1$,
`foup_arxiv.tex`, Theorem 3.6). -/
theorem profile_cutoff_wasserstein_iff {p : ℝ} (hp : 1 ≤ p) {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    (∀ r : ℝ, ∀ v ∈ hartmanOmegaSet Λ x,
      Tendsto (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • v + Z ω) PZ Z))) ↔
    (∀ ρ : ℝ, 0 < ρ → ∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x,
      rvWassersteinDist p PZ (fun ω ↦ ρ • v₁ + Z ω) PZ Z =
        rvWassersteinDist p PZ (fun ω ↦ ρ • v₂ + Z ω) PZ Z) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_zero_neBot
  have hlam_pos := hartmanRate_pos hΛ hx
  have hzpow_pos : 0 < (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) := zpow_pos hlam_pos _
  refine ⟨fun hlim ρ hρ v₁ hv₁ v₂ hv₂ ↦ ?_, fun hconst r v hv ↦ ?_⟩
  · set r : ℝ := -(Real.log (ρ / (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)))) /
      (hartmanRate Λ x * w)
    have hρ_eq : (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w) = ρ := by
      have harg : -hartmanRate Λ x * r * w =
          Real.log (ρ / (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ))) := by
        dsimp only [r]; field_simp [hlam_pos.ne', hw_pos.ne']
      rw [harg, Real.exp_log (div_pos hρ hzpow_pos), mul_div_cancel₀ _ hzpow_pos.ne']
    simpa only [hρ_eq] using tendsto_nhds_unique (hlim r v₁ hv₁) (hlim r v₂ hv₂)
  · obtain ⟨hrep, _, _⟩ :=
      window_cutoff_wasserstein hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw_pos hw
    obtain ⟨⟨vC, hvC, hC, _⟩, ⟨vH, hvH, hH, _⟩⟩ := hrep r
    set ρ : ℝ := (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
      Real.exp (-hartmanRate Λ x * r * w)
    have hρ_pos : 0 < ρ := mul_pos hzpow_pos (Real.exp_pos _)
    obtain ⟨M, hIcc⟩ := eventually_mem_Icc_multivariateWpDiscrepancy hp hΛ hx hX hS_lp hZ_lp hσ
      hLaw hS hw r
    exact tendsto_of_liminf_eq_limsup (hC.trans (hconst ρ hρ_pos vC hvC v hv))
      (hH.trans (hconst ρ hρ_pos vH hvH v hv))
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hIcc)
      (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hIcc)

/-- Constant-norm equivalence form of `profile_cutoff_wasserstein_iff`: Wasserstein-$p$ profile
cut-off holds if and only if $\omega(x)$ lies on a Euclidean sphere around the origin. -/
theorem profile_cutoff_wasserstein_iff_norm {p : ℝ} (hp : 1 ≤ p) {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    (∀ r : ℝ, ∀ v ∈ hartmanOmegaSet Λ x,
      Tendsto (fun ε ↦ multivariateWpDiscrepancy p PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w) * ‖v‖))) ↔
    (∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x, ‖v₁‖ = ‖v₂‖) := by
  have hZ_meas := hZ_lp.aestronglyMeasurable.aemeasurable
  simp_rw [← multivariateWpCutoffCurve_eq hp Λ x PZ hZ_meas w]
  rw [profile_cutoff_wasserstein_iff hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw_pos hw]
  refine ⟨fun h v₁ hv₁ v₂ hv₂ ↦ ?_, fun h ρ hρ v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  · have h1 := h 1 zero_lt_one v₁ hv₁ v₂ hv₂
    rwa [rvWassersteinDist_const_add_self hp hZ_meas,
      rvWassersteinDist_const_add_self hp hZ_meas, one_smul, one_smul] at h1
  · rw [rvWassersteinDist_const_add_self hp hZ_meas,
      rvWassersteinDist_const_add_self hp hZ_meas, norm_smul, norm_smul, h v₁ hv₁ v₂ hv₂]

/-- Bridge from Theorem 3.6 and Remark 3.7 to `HasProfileCutoff` with asymptotic diameter
$\infty$ (`⊤ : ℝ≥0∞`). -/
theorem hasProfileCutoff_multivariate_wasserstein {p : ℝ} (hp : 1 ≤ p)
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} {v₀ : EuclideanSpace ℝ (Fin m)}
    (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_lp : ∀ t ≥ 0, MemLp (S t) (ENNReal.ofReal p) PS)
    (hZ_lp : MemLp Z (ENNReal.ofReal p) PZ) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvWassersteinDist p PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (hv₀ : v₀ ∈ hartmanOmegaSet Λ x)
    (hconst : ∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x, ‖v₁‖ = ‖v₂‖) :
    HasProfileCutoff (multivariateWpDiscrepancy p PX X PZ Z σ) (multivariateCutoffTime Λ x σ) wF
      (fun r ↦ (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w) * ‖v₀‖) ⊤ := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_zero_neBot
  have hprof := (profile_cutoff_wasserstein_iff_norm hp hΛ hx hX hS_lp hZ_lp hσ hLaw hS hw_pos
    hw).mpr hconst
  have hlam_pos := hartmanRate_pos hΛ hx
  have hzpow_pos : 0 < (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) := zpow_pos hlam_pos _
  have hv₀_pos : 0 < ‖v₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ zero_notMem_hartmanOmegaSet hΛ hx (h0 ▸ hv₀)
  have hP_cont : Continuous fun r : ℝ ↦
      (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w) * ‖v₀‖ :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const
  have hP_pos : ∀ r : ℝ, 0 < (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
      Real.exp (-hartmanRate Λ x * r * w) * ‖v₀‖ := fun r ↦
    mul_pos (mul_pos hzpow_pos (Real.exp_pos _)) hv₀_pos
  have hP_top : Tendsto (fun r : ℝ ↦
      (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w) * ‖v₀‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_exp_neg_rate_atTop hlam_pos hw_pos).const_mul
      ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)))).mul_const ‖v₀‖
  have hP_bot : Tendsto (fun r : ℝ ↦
      (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w) * ‖v₀‖) atBot atTop :=
    ((tendsto_exp_neg_rate_atBot hlam_pos hw_pos).const_mul_atTop hzpow_pos).atTop_mul_const
      hv₀_pos
  rw [hasProfileCutoff_iff]
  exact ⟨hw.eventually (lt_mem_nhds hw_pos), tendsto_multivariateCutoffTime_atTop hΛ hx hσ,
    tendsto_window_div_multivariateCutoffTime hΛ hx hσ hw, hP_cont, hP_pos, fun _ ↦ le_top,
    fun r ↦ hprof r v₀ hv₀, hP_top, ENNReal.tendsto_ofReal_atTop.comp hP_bot, ENNReal.zero_lt_top⟩

end CutoffTheorems

/-! ### 3. Joint $m = 2$ Damped Harmonic Oscillator Cut-Off Witness -/

section PlanarWitness

private lemma hasDerivAt_toLp_fin {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {s : ℝ}
    (hf : ∀ k : Fin m, HasDerivAt (fun u ↦ f u k) (f' k) s) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 (f u)) (WithLp.toLp 2 f') s :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm :
    (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr hf)

private lemma linearDriftFlow_oscillator_fin_two (t : ℝ) :
    linearDriftFlow (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) t (WithLp.toLp 2 ![1, 0]) =
      WithLp.toLp 2 ![Real.exp (-t) * Real.cos t, -(Real.exp (-t) * Real.sin t)] := by
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Λ
  let h : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![Real.exp (-s) * Real.cos s, -(Real.exp (-s) * Real.sin s)]
  have hsol : ODE.IsLinearSol A 0 h := ODE.isLinearSol_iff.mpr fun s ↦ by
    rw [Pi.zero_apply, add_zero]
    have hA : A (h s) = WithLp.toLp 2
        ![-(Real.exp (-s) * Real.cos s) - Real.exp (-s) * Real.sin s,
          -(Real.exp (-s) * Real.cos s) + Real.exp (-s) * Real.sin s] := by
      ext i
      simp only [A, h, neg_apply, PiLp.neg_apply]
      rw [show (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Λ
          !₂[Real.exp (-s) * Real.cos s, -(Real.exp (-s) * Real.sin s)]).ofLp =
          Λ *ᵥ ![Real.exp (-s) * Real.cos s, -(Real.exp (-s) * Real.sin s)]
        from Matrix.ofLp_toEuclideanCLM _ _]
      fin_cases i <;>
        simp [Λ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hA]
    refine hasDerivAt_toLp_fin fun i ↦ ?_
    fin_cases i
    · exact ((((hasDerivAt_id' s).neg).exp).mul (Real.hasDerivAt_cos s)).congr_deriv
        (by simp only [Pi.neg_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; ring)
    · exact (((((hasDerivAt_id' s).neg).exp).mul (Real.hasDerivAt_sin s)).neg).congr_deriv
        (by simp only [Pi.neg_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero]; ring)
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  have h0 : h 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [h]
  rw [sub_zero, h0, smul_neg, ← neg_smul] at heq
  rw [linearDriftFlow_def]; exact heq.symm

private def unitSphereRot (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, -v 1; v 1, v 0]
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, v 1; -v 1, v 0]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hmul₁ : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hv_sq
    · ring
    · ring
    · linear_combination hv_sq
  have hmul₂ : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hv_sq
    · ring
    · ring
    · linear_combination hv_sq
  { toLinearEquiv :=
      { toLinearMap := M.toEuclideanLin
        invFun := Minv.toEuclideanLin
        left_inv := fun ω ↦ by
          simpa [Matrix.toLpLin_mul] using
            congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.toEuclideanLin ω) hmul₂
        right_inv := fun ω ↦ by
          simpa [Matrix.toLpLin_mul] using
            congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.toEuclideanLin ω) hmul₁ }
    norm_map' := fun ω ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
      simp only [LinearEquiv.coe_mk, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, M, Real.norm_eq_abs, sq_abs, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      linear_combination (ω 0 ^ 2 + ω 1 ^ 2) * hv_sq }

/-- Joint $m = 2$ non-vacuity witness for both total variation and Wasserstein-$p$ profile
cut-off (`hasProfileCutoff_multivariate_tv` and `hasProfileCutoff_multivariate_wasserstein`):
for the damped harmonic oscillator $\Lambda = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$,
initial state $x_0 = (1, 0)^\top$, unit scale $\sigma \equiv 1$, and standard two-dimensional
Gaussian noise $Z \sim \mathcal{N}(0, I_2)$, we have $\lambda(x_0) = 1$, $\ell(x_0) = 1$,
$\omega(x_0)$ is a non-singleton subset of the unit circle $\{v \mid \|v\| = 1\}$, and both TV
and Wasserstein-$p$ ($p \ge 1$) profile cut-off hold simultaneously. -/
theorem exists_fin_two_cutoff_tv_and_wasserstein :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let σ : ℝ → ℝ := fun _ ↦ 1
    let wF : ℝ → ℝ := fun _ ↦ 1
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let S : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ Z
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ε t ω ↦ linearDriftFlow Λ t x₀ + ε • S t ω
    (-Λ).IsHurwitzStable ∧
    x₀ ≠ 0 ∧
    hartmanRate Λ x₀ = 1 ∧
    hartmanSize Λ x₀ = 1 ∧
    x₀ ∈ hartmanOmegaSet Λ x₀ ∧
    WithLp.toLp 2 ![0, -1] ∈ hartmanOmegaSet Λ x₀ ∧
    (∀ v ∈ hartmanOmegaSet Λ x₀, ‖v‖ = 1) ∧
    HasProfileCutoff (multivariateTvDiscrepancy P X P Z σ)
      (multivariateCutoffTime Λ x₀ σ) wF
      (fun r ↦ rvTvDist P (fun ω ↦ Real.exp (-r) • x₀ + Z ω) P Z) 1 ∧
    (∀ p : ℝ, 1 ≤ p →
      HasProfileCutoff (multivariateWpDiscrepancy p P X P Z σ)
        (multivariateCutoffTime Λ x₀ σ) wF (fun r ↦ Real.exp (-r)) ⊤) := by
  intro Λ x₀ σ wF P Z S X
  have hΛ : (-Λ).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    simp [Λ, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hx₀ : x₀ ≠ 0 := by
    intro h0; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0; simp [x₀] at this
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [x₀]
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t]
  have hu_norm : ∀ t : ℝ, ‖u t‖ = 1 := fun t ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, neg_sq]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hu_lim : Tendsto (fun t : ℝ ↦
      ‖(Real.exp (1 * t) / t ^ (1 - 1)) • linearDriftFlow Λ t x₀ - u t‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun t ↦ ?_
    have heq : (Real.exp (1 * t) / t ^ (1 - 1)) • linearDriftFlow Λ t x₀ = u t := by
      rw [Nat.sub_self, pow_zero, div_one, one_mul,
        show linearDriftFlow Λ t x₀ = WithLp.toLp 2 ![Real.exp (-t) * Real.cos t,
          -(Real.exp (-t) * Real.sin t)] from linearDriftFlow_oscillator_fin_two t]
      ext i; fin_cases i
      · simp only [u, PiLp.smul_apply, smul_eq_mul]
        change Real.exp t * (Real.exp (-t) * Real.cos t) = Real.cos t
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      · simp only [u, PiLp.smul_apply, smul_eq_mul]
        change Real.exp t * (-(Real.exp (-t) * Real.sin t)) = -Real.sin t
        rw [mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [heq, sub_self, norm_zero]
  have hu_bdd : ∃ c B : ℝ, 0 < c ∧ ∀ t ≥ 0, c ≤ ‖u t‖ ∧ ‖u t‖ ≤ B :=
    ⟨1, 1, zero_lt_one, fun t _ ↦ ⟨(hu_norm t).ge, (hu_norm t).le⟩⟩
  have hrate : hartmanRate Λ x₀ = 1 :=
    hartmanRate_unique hΛ hx₀ zero_lt_one le_rfl hu_lim hu_bdd
  have hsize : hartmanSize Λ x₀ = 1 :=
    hartmanSize_unique hΛ hx₀ zero_lt_one le_rfl hu_lim hu_bdd
  have homega : hartmanOmegaSet Λ x₀ = omegaLimitSet u :=
    hartmanOmegaSet_eq_of_tendsto hΛ hx₀ zero_lt_one le_rfl hu_lim hu_bdd
  have hv_norm : ∀ v ∈ hartmanOmegaSet Λ x₀, ‖v‖ = 1 := fun v hv ↦ by
    rw [homega, mem_omegaLimitSet_iff_exists_seq] at hv
    obtain ⟨tn, _, htn⟩ := hv
    exact tendsto_nhds_unique ((continuous_norm.tendsto v).comp htn)
      (tendsto_const_nhds.congr fun n ↦ (hu_norm (tn n)).symm)
  have hx₀_mem : x₀ ∈ hartmanOmegaSet Λ x₀ := by
    rw [homega, mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi),
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity),
      tendsto_const_nhds.congr fun n ↦ ?_⟩
    ext i; fin_cases i
    · change 1 = Real.cos ((n : ℝ) * (2 * Real.pi))
      exact (Real.cos_nat_mul_two_pi n).symm
    · change 0 = -Real.sin ((n : ℝ) * (2 * Real.pi))
      have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
        simpa [Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_assoc, mul_left_comm] using
          Real.sin_nat_mul_pi (2 * n)
      rw [hsin, neg_zero]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hy₀_mem : y₀ ∈ hartmanOmegaSet Λ x₀ := by
    rw [homega, mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun n : ℕ ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi),
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)),
      tendsto_const_nhds.congr fun n ↦ ?_⟩
    ext i; fin_cases i
    · change 0 = Real.cos (Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
      rw [Real.cos_periodic.nat_mul n (Real.pi / 2), Real.cos_pi_div_two]
    · change -1 = -Real.sin (Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
      rw [Real.sin_periodic.nat_mul n (Real.pi / 2), Real.sin_pi_div_two]
  have hσ : IsAsymptoticCutoffScale σ := isAsymptoticCutoffScale_const zero_lt_one
  have hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have hLaw : HasLinearProcessLaw Λ x₀ P X P S :=
    hasLinearProcessLaw_iff.mpr fun _ _ _ _ ↦ rfl
  have hX_meas : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) P := fun _ _ _ _ ↦
    aemeasurable_const.add ((measurable_const_smul _).comp_aemeasurable aemeasurable_id)
  have hZ_meas : AEMeasurable Z P := aemeasurable_id
  have hZ_ac : P.map Z ≪ volume := by
    rw [show P.map Z = P from Measure.map_id]
    dsimp only [P]
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _
  have hS_tv : Tendsto (fun t ↦ rvTvDist P (fun ω ↦ (σ t)⁻¹ • S t ω) P Z) atTop (𝓝 0) := by
    have h0 : (fun t : ℝ ↦ rvTvDist P (fun ω ↦ (σ t)⁻¹ • S t ω) P Z) = fun _ ↦ 0 := by
      ext t; simp [σ, S, Z, show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω) = id from rfl]
    rw [h0]; exact tendsto_const_nhds
  have htv_rot : ∀ ρ : ℝ, 0 < ρ → ∀ v₁ ∈ hartmanOmegaSet Λ x₀, ∀ v₂ ∈ hartmanOmegaSet Λ x₀,
      rvTvDist P (fun ω ↦ ρ • v₁ + Z ω) P Z = rvTvDist P (fun ω ↦ ρ • v₂ + Z ω) P Z := by
    have hsphere : ∀ ρ : ℝ, ∀ v ∈ hartmanOmegaSet Λ x₀,
        rvTvDist P (fun ω ↦ ρ • v + Z ω) P Z = rvTvDist P (fun ω ↦ ρ • x₀ + Z ω) P Z := by
      intro ρ v hv
      let R := unitSphereRot v (hv_norm v hv)
      let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
        R.toHomeomorph.toMeasurableEquiv
      have hRx₀ : R x₀ = v := by
        ext i; fin_cases i <;>
          simp [R, unitSphereRot, Matrix.toLin'_apply, x₀]
      have hPe : P.map e = P := stdGaussian_map R
      have hmap_shift : (P.map (fun ω ↦ ρ • x₀ + ω)).map e = P.map (fun ω ↦ ρ • v + ω) := by
        have h1 : (P.map (fun ω ↦ ρ • x₀ + ω)).map e = P.map (fun ω ↦ R (ρ • x₀ + ω)) :=
          Measure.map_map e.measurable (measurable_const_add _)
        have h2 : P.map (fun ω ↦ ρ • v + ω) = P.map (fun ω ↦ ρ • v + R ω) := by
          conv_lhs => rw [← hPe]
          exact Measure.map_map (measurable_const_add (ρ • v)) e.measurable
        rw [h1, h2]
        congr 1; funext ω
        rw [map_add, map_smul, hRx₀]
      rw [rvTvDist_def, rvTvDist_def,
        show (fun ω ↦ ρ • v + Z ω) = (fun ω ↦ ρ • v + ω) from rfl,
        show (fun ω ↦ ρ • x₀ + Z ω) = (fun ω ↦ ρ • x₀ + ω) from rfl, Measure.map_id,
        probTvDist_def, probTvDist_def, ← hmap_shift]
      nth_rw 2 [← hPe]
      rw [MeasureTheory.tvDist_map_eq_of_measurableEquiv e (P.map (fun ω ↦ ρ • x₀ + ω)) P]
    intro ρ _ v₁ hv₁ v₂ hv₂
    rw [hsphere ρ v₁ hv₁, hsphere ρ v₂ hv₂]
  have htv_cut := hasProfileCutoff_multivariate_tv hΛ hx₀ hX_meas (fun _ _ ↦ hZ_meas) hZ_meas
    hZ_ac hσ hLaw hS_tv zero_lt_one hw hx₀_mem htv_rot
  have htv_cut' : HasProfileCutoff (multivariateTvDiscrepancy P X P Z σ)
      (multivariateCutoffTime Λ x₀ σ) wF
      (fun r ↦ rvTvDist P (fun ω ↦ Real.exp (-r) • x₀ + Z ω) P Z) 1 := by
    simpa only [hrate, hsize, Nat.sub_self, Nat.cast_one, sub_self, zpow_zero, one_mul,
      neg_mul, mul_one] using htv_cut
  refine ⟨hΛ, hx₀, hrate, hsize, hx₀_mem, hy₀_mem, hv_norm, htv_cut', fun p hp ↦ ?_⟩
  have hZ_lp : MemLp Z (ENNReal.ofReal p) P :=
    IsGaussian.memLp_id P (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hS_wp : Tendsto (fun t ↦ rvWassersteinDist p P (fun ω ↦ (σ t)⁻¹ • S t ω) P Z) atTop
      (𝓝 0) := by
    have h0 : (fun t : ℝ ↦ rvWassersteinDist p P (fun ω ↦ (σ t)⁻¹ • S t ω) P Z) =
        fun _ ↦ 0 := by
      ext t; simp [σ, S, Z, show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω) = id from rfl]
    rw [h0]; exact tendsto_const_nhds
  have hwp_cut := hasProfileCutoff_multivariate_wasserstein hp hΛ hx₀ hX_meas (fun _ _ ↦ hZ_lp)
    hZ_lp hσ hLaw hS_wp zero_lt_one hw hx₀_mem
    fun v₁ hv₁ v₂ hv₂ ↦ (hv_norm v₁ hv₁).trans (hv_norm v₂ hv₂).symm
  simpa only [hrate, hsize, Nat.sub_self, Nat.cast_one, sub_self, zpow_zero, one_mul,
    neg_mul, mul_one, hx₀_norm] using hwp_cut

end PlanarWitness

end Papers.arxiv_2502_07911

end
