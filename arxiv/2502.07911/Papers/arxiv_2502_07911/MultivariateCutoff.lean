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

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Canonical Spectral Parameters and Multivariate Total Variation Cut-Off

This module establishes canonical spectral parameter extraction, choice-independence uniqueness,
and the multivariate window cut-off and profile cut-off theorems in total variation distance for
general linear processes in law for `arXiv:2502.07911v1` under standard Lean axioms.

## Main declarations

- **Canonical spectral parameters and uniqueness**: `hartmanRate`, `hartmanSize`,
  `hartmanTrajectory`, `hartmanOmegaSet`, `multivariateCutoffTime`, `hartmanRate_pos`,
  `hartmanSize_mem`, `tendsto_norm_linearDriftFlow_sub_hartmanTrajectory`,
  `nonempty_hartmanOmegaSet`, `isCompact_hartmanOmegaSet`, `zero_notMem_hartmanOmegaSet`,
  `exists_pos_bounds_hartmanOmegaSet`, `hartmanRate_unique`, `hartmanSize_unique`,
  `hartmanOmegaSet_eq_omegaLimitSet_rescaledFlow`, `hartmanOmegaSet_eq_of_tendsto`,
  `hartmanParameters_dim_one`.
- **Shared asymptotic perturbation and cluster-point lemmas**:
  `liminf_and_limsup_eq_of_tendsto_abs_sub`, `mapClusterPt_congr_of_tendsto_abs_sub`,
  `exists_mem_omegaLimitSet_eq_of_mapClusterPt`, `exists_liminf_and_limsup_eq_in_omegaSet`,
  `mapClusterPt_of_mem_omegaLimitSet_of_continuousOn`, `tendsto_drift_sub_mode_norm_zero`,
  `map_rescaled_linear_process`.
- **Multivariate total variation cut-off**: `multivariateTvDiscrepancy`,
  `multivariateTvDiscrepancy_eq_drift_add_noise`,
  `abs_multivariateTvDiscrepancy_sub_drift_shift_le`,
  `liminf_and_limsup_multivariateTvDiscrepancy_eq_drift_shift`,
  `abs_rvTvDist_mode_shift_sub_drift_shift_le`,
  `liminf_and_limsup_multivariateTvDiscrepancy_eq_mode_shift`,
  `setOf_mapClusterPt_multivariateTvDiscrepancy`, `window_cutoff_tv`, `profile_cutoff_tv_iff`,
  `hasProfileCutoff_multivariate_tv`, `integral_linearProcess_eq_linearDriftFlow`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`):
- Section 3 (`\label{eq:basin}`,
  lines 460–496): `hartmanRate`, `hartmanSize`, `hartmanTrajectory`, `hartmanOmegaSet`,
  `multivariateCutoffTime`, and their compactness, positivity, and uniqueness theorems.
- Subsection 3.1 (`\label{th:tvgeneral}`, lines 502–564) and Appendix A
  (`\label{eq:cero}`–`\label{e:inferior}`, lines 910–1120): `multivariateTvDiscrepancy`,
  `window_cutoff_tv`, `profile_cutoff_tv_iff`.

## Formalization Notes

- In Theorems 3.2 and 3.4 (`foup_arxiv.tex` lines 502–564, 1039, 1082), shift-continuity of
  `d_TV(v + Z, Z)` requires absolute continuity of the limiting law (`PZ.map Z ≪ volume`).
- In Theorem 3.2 (`foup_arxiv.tex` lines 513, 1035), fixed-shift ratio convergence is strengthened
  to `IsAsymptoticCutoffScale σ` so equation (A.11) holds along `t^cut_ε + r w_ε ~ t*_ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Canonical Spectral Parameters, $\omega$-Limit Set, and Uniqueness -/

section SpectralParameters

variable {m : ℕ}

/-- Leading exponential decay rate $\lambda(x) > 0$ of $e^{-\Lambda t} x$ when $-\Lambda$ is
Hurwitz stable and $x \ne 0$, defaulting to $0$ otherwise. -/
def hartmanRate (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  @dite ℝ ((-Λ).IsHurwitzStable ∧ x ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (exists_hartmanGrobman_asymptotics h.1 h.2).choose) (fun _ ↦ 0)

theorem hartmanRate_def (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hartmanRate Λ x = @dite ℝ ((-Λ).IsHurwitzStable ∧ x ≠ 0) (Classical.propDecidable _)
      (fun h ↦ (exists_hartmanGrobman_asymptotics h.1 h.2).choose) (fun _ ↦ 0) := by rfl

/-- Polynomial Jordan-block size parameter $\ell(x) \in \{1, \dots, m\}$ of $e^{-\Lambda t} x$
when $-\Lambda$ is Hurwitz stable and $x \ne 0$, defaulting to $1$ otherwise. -/
def hartmanSize (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℕ :=
  @dite ℕ ((-Λ).IsHurwitzStable ∧ x ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (exists_hartmanGrobman_asymptotics h.1 h.2).choose_spec.choose) (fun _ ↦ 1)

theorem hartmanSize_def (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hartmanSize Λ x = @dite ℕ ((-Λ).IsHurwitzStable ∧ x ≠ 0) (Classical.propDecidable _)
      (fun h ↦ (exists_hartmanGrobman_asymptotics h.1 h.2).choose_spec.choose) (fun _ ↦ 1) := by
  rfl

/-- Leading oscillatory mode trajectory $v(t; x)$ associated to $(\Lambda, x)$ when $-\Lambda$ is
Hurwitz stable and $x \ne 0$, defaulting to $0$ otherwise. -/
def hartmanTrajectory (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ → EuclideanSpace ℝ (Fin m) :=
  @dite (ℝ → EuclideanSpace ℝ (Fin m)) ((-Λ).IsHurwitzStable ∧ x ≠ 0) (Classical.propDecidable _)
    (fun h ↦
      let h4 :=
        (exists_hartmanGrobman_asymptotics h.1 h.2).choose_spec.choose_spec.choose_spec.choose_spec
      realModeTrajectory h4.choose h4.choose_spec.choose)
    (fun _ ↦ 0)

theorem hartmanTrajectory_def (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hartmanTrajectory Λ x =
      @dite (ℝ → EuclideanSpace ℝ (Fin m)) ((-Λ).IsHurwitzStable ∧ x ≠ 0)
        (Classical.propDecidable _)
        (fun h ↦
          let h4 := (exists_hartmanGrobman_asymptotics
            h.1 h.2).choose_spec.choose_spec.choose_spec.choose_spec
          realModeTrajectory h4.choose h4.choose_spec.choose)
        (fun _ ↦ 0) := by rfl

/-- Continuous-time $\omega$-limit set $\omega(x)$ of `hartmanTrajectory Λ x`. -/
def hartmanOmegaSet (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  omegaLimitSet (hartmanTrajectory Λ x)

theorem hartmanOmegaSet_def (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hartmanOmegaSet Λ x = omegaLimitSet (hartmanTrajectory Λ x) := by rfl

@[simp, grind =]
theorem mem_hartmanOmegaSet_iff {Λ : Matrix (Fin m) (Fin m) ℝ} {x w : EuclideanSpace ℝ (Fin m)} :
    w ∈ hartmanOmegaSet Λ x ↔ MapClusterPt w atTop (hartmanTrajectory Λ x) := by
  rw [hartmanOmegaSet_def, mem_omegaLimitSet_iff]

/-- Multivariate cut-off time scale $t^{\mathsf{cut}}_\varepsilon$ determined by $(\Lambda, x)$ and
noise scale $\sigma$. -/
def multivariateCutoffTime (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (σ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  cutoffTime (hartmanRate Λ x) (hartmanSize Λ x) σ ε

theorem multivariateCutoffTime_def (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (σ : ℝ → ℝ) (ε : ℝ) :
    multivariateCutoffTime Λ x σ ε = cutoffTime (hartmanRate Λ x) (hartmanSize Λ x) σ ε := by rfl

private lemma hartman_chosen_spec {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ∃ (mStar : ℕ) (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ),
      0 < hartmanRate Λ x ∧ (1 ≤ hartmanSize Λ x ∧ hartmanSize Λ x ≤ m) ∧
      1 ≤ mStar ∧ LinearIndependent ℂ v ∧
      (∀ t : ℝ, ∀ i : Fin m, oscillatoryModeSum θ v t i = (realModeTrajectory θ v t i : ℂ)) ∧
      hartmanTrajectory Λ x = realModeTrajectory θ v ∧
      Tendsto (fun t : ℝ ↦ ‖(Real.exp (hartmanRate Λ x * t) / t ^ (hartmanSize Λ x - 1)) •
          linearDriftFlow Λ t x - hartmanTrajectory Λ x t‖) atTop (𝓝 0) ∧
      (∃ c B : ℝ, 0 < c ∧ c ≤ B ∧
        ∀ t : ℝ, c ≤ ‖hartmanTrajectory Λ x t‖ ∧ ‖hartmanTrajectory Λ x t‖ ≤ B) := by
  have hcond : (-Λ).IsHurwitzStable ∧ x ≠ 0 := ⟨hΛ, hx⟩
  let h0 := exists_hartmanGrobman_asymptotics hcond.1 hcond.2
  let h1 := h0.choose_spec; let h2 := h1.choose_spec; let h3 := h2.choose_spec
  let h4 := h3.choose_spec; let h5 := h4.choose_spec
  obtain ⟨hlam, hℓ, hmStar, _, _, _, _, hv_lin, hreal, htend, hbounds, _, _⟩ := h5.choose_spec
  have hrate : hartmanRate Λ x = h0.choose := by rw [hartmanRate_def]; exact dite_eq_left hcond
  have hsize : hartmanSize Λ x = h1.choose := by rw [hartmanSize_def]; exact dite_eq_left hcond
  have htraj : hartmanTrajectory Λ x = realModeTrajectory h4.choose h5.choose := by
    rw [hartmanTrajectory_def]; exact dite_eq_left hcond
  refine ⟨h2.choose, h4.choose, h5.choose, ?_, ?_, hmStar.1, hv_lin, hreal, htraj, ?_, ?_⟩
  · rwa [hrate]
  · rwa [hsize]
  · rwa [hrate, hsize, htraj]
  · rwa [htraj]

/-- Positivity $\lambda(x) > 0$ when $-\Lambda$ is Hurwitz stable and $x \ne 0$. -/
theorem hartmanRate_pos {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) : 0 < hartmanRate Λ x := by
  obtain ⟨_, _, _, hpos, _⟩ := hartman_chosen_spec hΛ hx; exact hpos

/-- Nonnegativity $\lambda(x) \ge 0$ of `hartmanRate` for all $\Lambda$ and $x$. -/
theorem hartmanRate_nonneg (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ hartmanRate Λ x := by
  classical
  by_cases h : (-Λ).IsHurwitzStable ∧ x ≠ 0
  · exact (hartmanRate_pos h.1 h.2).le
  · rw [hartmanRate_def, dite_eq_right h]

@[simp]
theorem hartmanRate_zero_vec (Λ : Matrix (Fin m) (Fin m) ℝ) : hartmanRate Λ 0 = 0 := by
  rw [hartmanRate_def, dite_eq_right (fun ⟨_, h0⟩ ↦ h0 rfl)]

/-- Range $1 \le \ell(x) \le m$ when $-\Lambda$ is Hurwitz stable and $x \ne 0$. -/
theorem hartmanSize_mem {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    1 ≤ hartmanSize Λ x ∧ hartmanSize Λ x ≤ m := by
  obtain ⟨_, _, _, _, hmem, _⟩ := hartman_chosen_spec hΛ hx; exact hmem

/-- Unconditional lower bound $1 \le \ell(x)$ for all $\Lambda$ and $x$. -/
theorem one_le_hartmanSize (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    1 ≤ hartmanSize Λ x := by
  classical
  by_cases h : (-Λ).IsHurwitzStable ∧ x ≠ 0
  · exact (hartmanSize_mem h.1 h.2).1
  · rw [hartmanSize_def, dite_eq_right h]

@[simp]
theorem hartmanSize_zero_vec (Λ : Matrix (Fin m) (Fin m) ℝ) : hartmanSize Λ 0 = 1 := by
  rw [hartmanSize_def, dite_eq_right (fun ⟨_, h0⟩ ↦ h0 rfl)]

@[simp]
theorem hartmanTrajectory_zero_vec (Λ : Matrix (Fin m) (Fin m) ℝ) :
    hartmanTrajectory Λ 0 = 0 := by
  rw [hartmanTrajectory_def, dite_eq_right (fun ⟨_, h0⟩ ↦ h0 rfl)]

/-- Equivalence between integer-exponent and reciprocal-natural-power forms of
$\lambda(x)^{1 - \ell(x)}$. -/
theorem hartmanRate_zpow_one_sub_eq_inv_pow (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) =
      ((hartmanRate Λ x) ^ (hartmanSize Λ x - 1))⁻¹ := by
  have hℓ := one_le_hartmanSize Λ x
  rw [show (1 - (hartmanSize Λ x : ℤ)) = -((hartmanSize Λ x - 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast]

/-- Rescaled linear drift convergence $\|(e^{\lambda(x) t} / t^{\ell(x) - 1}) e^{-\Lambda t} x
- v(t; x)\| \to 0$ as $t \to +\infty$. -/
theorem tendsto_norm_linearDriftFlow_sub_hartmanTrajectory {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖(Real.exp (hartmanRate Λ x * t) / t ^ (hartmanSize Λ x - 1)) •
        linearDriftFlow Λ t x - hartmanTrajectory Λ x t‖) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, htend, _⟩ := hartman_chosen_spec hΛ hx; exact htend

/-- Uniform positive lower and upper norm bounds for `hartmanTrajectory Λ x` on $\mathbb{R}$. -/
theorem exists_pos_bounds_hartmanTrajectory {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ∃ c B : ℝ, 0 < c ∧ c ≤ B ∧
      ∀ t : ℝ, c ≤ ‖hartmanTrajectory Λ x t‖ ∧ ‖hartmanTrajectory Λ x t‖ ≤ B := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbounds⟩ := hartman_chosen_spec hΛ hx; exact hbounds

/-- Nonemptiness $\omega(x) \ne \emptyset$ when $-\Lambda$ is Hurwitz stable and $x \ne 0$. -/
theorem nonempty_hartmanOmegaSet {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) : (hartmanOmegaSet Λ x).Nonempty := by
  obtain ⟨_, _, _, _, _, hmStar, hv_lin, hreal, htraj, _, _⟩ := hartman_chosen_spec hΛ hx
  rw [hartmanOmegaSet_def, htraj]
  exact nonempty_omegaLimitSet_realModeTrajectory hmStar hv_lin hreal

/-- Compactness of $\omega(x)$ in $\mathbb{R}^m$ when $-\Lambda$ is Hurwitz stable and $x \ne 0$. -/
theorem isCompact_hartmanOmegaSet {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) : IsCompact (hartmanOmegaSet Λ x) := by
  obtain ⟨_, _, _, _, _, hmStar, hv_lin, hreal, htraj, _, _⟩ := hartman_chosen_spec hΛ hx
  rw [hartmanOmegaSet_def, htraj]
  exact isCompact_omegaLimitSet_realModeTrajectory hmStar hv_lin hreal

/-- Uniform positive lower and upper Euclidean norm bounds across $\omega(x)$. -/
theorem exists_pos_bounds_hartmanOmegaSet {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ∃ c B : ℝ, 0 < c ∧ c ≤ B ∧ ∀ w ∈ hartmanOmegaSet Λ x, c ≤ ‖w‖ ∧ ‖w‖ ≤ B := by
  obtain ⟨_, _, _, _, _, hmStar, hv_lin, hreal, htraj, _, _⟩ := hartman_chosen_spec hΛ hx
  rw [hartmanOmegaSet_def, htraj]
  exact exists_pos_bounds_omegaLimitSet_realModeTrajectory hmStar hv_lin hreal

/-- Exclusion $0 \notin \omega(x)$ when $-\Lambda$ is Hurwitz stable and $x \ne 0$. -/
theorem zero_notMem_hartmanOmegaSet {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin m)) ∉ hartmanOmegaSet Λ x := by
  obtain ⟨_, _, _, _, _, hmStar, hv_lin, hreal, htraj, _, _⟩ := hartman_chosen_spec hΛ hx
  rw [hartmanOmegaSet_def, htraj]
  exact zero_notMem_omegaLimitSet_realModeTrajectory hmStar hv_lin hreal

/-- Divergence $t^{\mathsf{cut}}_\varepsilon \to +\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_multivariateCutoffTime_atTop {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {σ : ℝ → ℝ} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    (hσ : IsAsymptoticCutoffScale σ) :
    Tendsto (multivariateCutoffTime Λ x σ) (𝓝[>] (0 : ℝ)) atTop :=
  (tendsto_cutoffTime_atTop (ℓ := hartmanSize Λ x) (hartmanRate_pos hΛ hx) hσ).congr
    fun ε ↦ (multivariateCutoffTime_def Λ x σ ε).symm

/-- Vanishing window-to-cut-off ratio $w_\varepsilon / t^{\mathsf{cut}}_\varepsilon \to 0$. -/
theorem tendsto_window_div_multivariateCutoffTime {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {σ w : ℝ → ℝ} {w₀ : ℝ} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    (hσ : IsAsymptoticCutoffScale σ) (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀)) :
    Tendsto (fun ε ↦ w ε / multivariateCutoffTime Λ x σ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [multivariateCutoffTime_def] using
    tendsto_window_div_cutoffTime (ℓ := hartmanSize Λ x) (hartmanRate_pos hΛ hx) hσ hw

/-- Divergence $t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon \to +\infty$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_multivariateCutoffTime_add_window_atTop {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {σ w : ℝ → ℝ} {w₀ : ℝ} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    (hσ : IsAsymptoticCutoffScale σ) (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀)) (r : ℝ) :
    Tendsto (fun ε ↦ multivariateCutoffTime Λ x σ ε + r * w ε) (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [multivariateCutoffTime_def] using
    tendsto_cutoffTime_add_window_atTop (ℓ := hartmanSize Λ x) (hartmanRate_pos hΛ hx) hσ hw r

/-- Cut-off prefactor limit along $t_\varepsilon = t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon$
for the canonical parameters $(\lambda(x), \ell(x))$. -/
theorem tendsto_multivariateCutoff_prefactor {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {σ w : ℝ → ℝ} {w₀ : ℝ} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    (hσ : IsAsymptoticCutoffScale σ) (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀)) (r : ℝ) :
    Tendsto (fun ε ↦
      (multivariateCutoffTime Λ x σ ε + r * w ε) ^ (hartmanSize Λ x - 1) *
        Real.exp (-hartmanRate Λ x * (multivariateCutoffTime Λ x σ ε + r * w ε)) /
        (ε * σ (multivariateCutoffTime Λ x σ ε + r * w ε)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w₀))) := by
  simpa only [multivariateCutoffTime_def] using
    tendsto_cutoff_prefactor (hartmanRate_pos hΛ hx) (hartmanSize_mem hΛ hx).1 hσ hw r

/-- Asymptotically equivalent trajectories in a normed space have identical $\omega$-limit sets. -/
theorem omegaLimitSet_eq_of_tendsto_norm_sub_zero {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} (hfg : Tendsto (fun t : ℝ ↦ ‖f t - g t‖) atTop (𝓝 0)) :
    omegaLimitSet f = omegaLimitSet g := by
  have hsub {u₁ u₂ : ℝ → E} (h : Tendsto (fun t : ℝ ↦ ‖u₁ t - u₂ t‖) atTop (𝓝 0)) :
      omegaLimitSet u₁ ⊆ omegaLimitSet u₂ := fun w hw ↦ by
    obtain ⟨tn, htn, hutn⟩ := mem_omegaLimitSet_iff_exists_seq.mp hw
    refine mem_omegaLimitSet_iff_exists_seq.mpr ⟨tn, htn, ?_⟩
    simpa [Function.comp_def, sub_sub_cancel, sub_zero] using
      hutn.sub (tendsto_zero_iff_norm_tendsto_zero.mpr (h.comp htn))
  exact Subset.antisymm (hsub hfg) (hsub <| hfg.congr fun t ↦ norm_sub_rev (f t) (g t))

/-- Choice-free characterization of $\omega(x)$ directly as the $\omega$-limit set of the rescaled
linear drift flow $t \mapsto (e^{\lambda(x) t} / t^{\ell(x) - 1}) e^{-\Lambda t} x$. -/
theorem hartmanOmegaSet_eq_omegaLimitSet_rescaledFlow {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    hartmanOmegaSet Λ x = omegaLimitSet (fun t : ℝ ↦
      (Real.exp (hartmanRate Λ x * t) / t ^ (hartmanSize Λ x - 1)) • linearDriftFlow Λ t x) := by
  rw [hartmanOmegaSet_def]
  exact (omegaLimitSet_eq_of_tendsto_norm_sub_zero
    (tendsto_norm_linearDriftFlow_sub_hartmanTrajectory hΛ hx)).symm

private lemma hartman_rate_and_size_unique_aux {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0)
    {lam' : ℝ} (_hlam' : 0 < lam') {ℓ' : ℕ} (hℓ' : 1 ≤ ℓ')
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_lim : Tendsto (fun t : ℝ ↦
      ‖(Real.exp (lam' * t) / t ^ (ℓ' - 1)) • linearDriftFlow Λ t x - u t‖) atTop (𝓝 0))
    (hu_bdd : ∃ c B : ℝ, 0 < c ∧ ∀ t ≥ 0, c ≤ ‖u t‖ ∧ ‖u t‖ ≤ B) :
    hartmanRate Λ x = lam' ∧ hartmanSize Λ x = ℓ' := by
  have hℓ : 1 ≤ hartmanSize Λ x := (hartmanSize_mem hΛ hx).1
  obtain ⟨c₁, B₁, hc₁, _, hv_bdd⟩ := exists_pos_bounds_hartmanTrajectory hΛ hx
  obtain ⟨c₂, B₂, hc₂, hu_t⟩ := hu_bdd
  have h_ev {a c₀ B₀ : ℝ} {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin m)} (hc₀ : 0 < c₀)
      (hlim : Tendsto (fun t : ℝ ↦
        ‖(Real.exp (a * t) / t ^ d) • linearDriftFlow Λ t x - w t‖) atTop (𝓝 0))
      (hbdd : ∀ t ≥ 0, c₀ ≤ ‖w t‖ ∧ ‖w t‖ ≤ B₀) :
      ∀ᶠ t : ℝ in atTop, c₀ / 2 ≤ ‖(Real.exp (a * t) / t ^ d) • linearDriftFlow Λ t x‖ ∧
        ‖(Real.exp (a * t) / t ^ d) • linearDriftFlow Λ t x‖ ≤ B₀ + 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds (lt_min (half_pos hc₀) zero_lt_one))] with t ht0 ht
    have hw := hbdd t ht0
    have h1 := norm_sub_norm_le ((Real.exp (a * t) / t ^ d) • linearDriftFlow Λ t x) (w t)
    have h2 := norm_sub_norm_le (w t) ((Real.exp (a * t) / t ^ d) • linearDriftFlow Λ t x)
    rw [norm_sub_rev] at h2
    exact ⟨by linarith [(lt_min_iff.mp ht).1, hw.1], by linarith [(lt_min_iff.mp ht).2, hw.2]⟩
  have hf_ev := h_ev hc₁ (tendsto_norm_linearDriftFlow_sub_hartmanTrajectory hΛ hx)
    (fun t _ ↦ hv_bdd t)
  have hg_ev := h_ev hc₂ hu_lim hu_t
  have hno_ratio {a₁ a₂ c₀ B₀ : ℝ} {d₁ d₂ : ℕ} (hc₀ : 0 < c₀) (hB₀ : 0 < B₀)
      (h1 : ∀ᶠ t : ℝ in atTop, ‖(Real.exp (a₁ * t) / t ^ d₁) • linearDriftFlow Λ t x‖ ≤ B₀)
      (h2 : ∀ᶠ t : ℝ in atTop, c₀ ≤ ‖(Real.exp (a₂ * t) / t ^ d₂) • linearDriftFlow Λ t x‖) :
      ¬ Tendsto (fun t : ℝ ↦ Real.exp ((a₂ - a₁) * t) * t ^ d₁ / t ^ d₂) atTop (𝓝 0) := by
    intro hlim0
    obtain ⟨t, ht0, h1t, h2t, hlt⟩ := (eventually_gt_atTop (0 : ℝ) |>.and
      (h1.and (h2.and (hlim0.eventually (gt_mem_nhds (div_pos hc₀ hB₀)))))).exists
    have hR : 0 < Real.exp ((a₂ - a₁) * t) * t ^ d₁ / t ^ d₂ :=
      div_pos (mul_pos (Real.exp_pos _) (pow_pos ht0 _)) (pow_pos ht0 _)
    have heq : (Real.exp (a₂ * t) / t ^ d₂) • linearDriftFlow Λ t x =
        (Real.exp ((a₂ - a₁) * t) * t ^ d₁ / t ^ d₂) •
          ((Real.exp (a₁ * t) / t ^ d₁) • linearDriftFlow Λ t x) := by
      rw [smul_smul]; congr 1
      rw [show (a₂ - a₁) * t = a₂ * t - a₁ * t by ring, Real.exp_sub]
      field_simp [(Real.exp_pos (a₁ * t)).ne', ht0.ne']
    have hnorm : ‖(Real.exp (a₂ * t) / t ^ d₂) • linearDriftFlow Λ t x‖ =
        (Real.exp ((a₂ - a₁) * t) * t ^ d₁ / t ^ d₂) *
          ‖(Real.exp (a₁ * t) / t ^ d₁) • linearDriftFlow Λ t x‖ := by
      rw [heq, norm_smul, Real.norm_of_nonneg hR.le]
    have hle : c₀ / B₀ ≤ Real.exp ((a₂ - a₁) * t) * t ^ d₁ / t ^ d₂ := by
      rw [div_le_iff₀ hB₀]; nlinarith [h1t, h2t, hR]
    linarith
  have hno_fwd := hno_ratio (half_pos hc₂) (by linarith [(hv_bdd 0).1, (hv_bdd 0).2])
    (hf_ev.mono fun _ h ↦ h.2) (hg_ev.mono fun _ h ↦ h.1)
  have hno_rev := hno_ratio (half_pos hc₁) (by linarith [(hu_t 0 le_rfl).1, (hu_t 0 le_rfl).2])
    (hg_ev.mono fun _ h ↦ h.2) (hf_ev.mono fun _ h ↦ h.1)
  have hexp_decay {δ : ℝ} (hδ : 0 < δ) (k p : ℕ) :
      Tendsto (fun t : ℝ ↦ Real.exp (-δ * t) * t ^ k / t ^ p) atTop (𝓝 0) := by
    have hscale : Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-δ * t)) atTop (𝓝 0) := by
      simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop' hδ)).const_mul (δ ^ k)⁻¹).congr fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [mul_pow]; field_simp [hδ.ne']
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦
        div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (zero_le_one.trans ht) _))
          (pow_nonneg (zero_le_one.trans ht) _))
      (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ ?_) hscale
    rw [mul_comm (Real.exp (-δ * t))]
    exact div_le_self (mul_nonneg (pow_nonneg (zero_le_one.trans ht) _) (Real.exp_nonneg _))
      (one_le_pow₀ ht)
  have hlam_eq : hartmanRate Λ x = lam' := by
    rcases lt_trichotomy (hartmanRate Λ x) lam' with hlt | heq | hgt
    · exact False.elim <| hno_rev <| (hexp_decay (sub_pos.mpr hlt) (ℓ' - 1)
        (hartmanSize Λ x - 1)).congr fun t ↦ by rw [show hartmanRate Λ x - lam' =
          -(lam' - hartmanRate Λ x) by ring]
    · exact heq
    · exact False.elim <| hno_fwd <| (hexp_decay (sub_pos.mpr hgt) (hartmanSize Λ x - 1)
        (ℓ' - 1)).congr fun t ↦ by rw [show lam' - hartmanRate Λ x =
          -(hartmanRate Λ x - lam') by ring]
  refine ⟨hlam_eq, ?_⟩
  have hpow_decay {d₁ d₂ : ℕ} (hd : d₁ < d₂) :
      Tendsto (fun t : ℝ ↦ t ^ d₁ / t ^ d₂) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (Nat.sub_pos_of_lt hd).ne')).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply]
    have hd₂ : d₂ = d₁ + (d₂ - d₁) := by omega
    conv_rhs => rw [hd₂, pow_add]
    field_simp [ht.ne']
  rcases lt_trichotomy (hartmanSize Λ x) ℓ' with hlt | heq | hgt
  · exact False.elim <| hno_fwd <|
      (hpow_decay (d₁ := hartmanSize Λ x - 1) (d₂ := ℓ' - 1) (by omega)).congr fun t ↦ by
        rw [hlam_eq, sub_self, zero_mul, Real.exp_zero, one_mul]
  · exact heq
  · exact False.elim <| hno_rev <|
      (hpow_decay (d₁ := ℓ' - 1) (d₂ := hartmanSize Λ x - 1) (by omega)).congr fun t ↦ by
        rw [hlam_eq, sub_self, zero_mul, Real.exp_zero, one_mul]

/-- Uniqueness of the exponential decay rate $\lambda(x)$. -/
theorem hartmanRate_unique {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) {lam' : ℝ} (hlam' : 0 < lam') {ℓ' : ℕ}
    (hℓ' : 1 ≤ ℓ') {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_lim : Tendsto (fun t : ℝ ↦
      ‖(Real.exp (lam' * t) / t ^ (ℓ' - 1)) • linearDriftFlow Λ t x - u t‖) atTop (𝓝 0))
    (hu_bdd : ∃ c B : ℝ, 0 < c ∧ ∀ t ≥ 0, c ≤ ‖u t‖ ∧ ‖u t‖ ≤ B) :
    hartmanRate Λ x = lam' :=
  (hartman_rate_and_size_unique_aux hΛ hx hlam' hℓ' hu_lim hu_bdd).1

/-- Uniqueness of the polynomial size parameter $\ell(x)$. -/
theorem hartmanSize_unique {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) {lam' : ℝ} (hlam' : 0 < lam') {ℓ' : ℕ}
    (hℓ' : 1 ≤ ℓ') {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_lim : Tendsto (fun t : ℝ ↦
      ‖(Real.exp (lam' * t) / t ^ (ℓ' - 1)) • linearDriftFlow Λ t x - u t‖) atTop (𝓝 0))
    (hu_bdd : ∃ c B : ℝ, 0 < c ∧ ∀ t ≥ 0, c ≤ ‖u t‖ ∧ ‖u t‖ ≤ B) :
    hartmanSize Λ x = ℓ' :=
  (hartman_rate_and_size_unique_aux hΛ hx hlam' hℓ' hu_lim hu_bdd).2

/-- Uniqueness of the $\omega$-limit set $\omega(x)$. -/
theorem hartmanOmegaSet_eq_of_tendsto {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) {lam' : ℝ} (hlam' : 0 < lam') {ℓ' : ℕ}
    (hℓ' : 1 ≤ ℓ') {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_lim : Tendsto (fun t : ℝ ↦
      ‖(Real.exp (lam' * t) / t ^ (ℓ' - 1)) • linearDriftFlow Λ t x - u t‖) atTop (𝓝 0))
    (hu_bdd : ∃ c B : ℝ, 0 < c ∧ ∀ t ≥ 0, c ≤ ‖u t‖ ∧ ‖u t‖ ≤ B) :
    hartmanOmegaSet Λ x = omegaLimitSet u := by
  obtain ⟨hlam_eq, hℓ_eq⟩ := hartman_rate_and_size_unique_aux hΛ hx hlam' hℓ' hu_lim hu_bdd
  rw [hartmanOmegaSet_eq_omegaLimitSet_rescaledFlow hΛ hx, hlam_eq, hℓ_eq]
  exact omegaLimitSet_eq_of_tendsto_norm_sub_zero hu_lim

/-- One-dimensional specialization of `hartmanRate`, `hartmanSize`, and `hartmanOmegaSet`. -/
theorem hartmanParameters_dim_one {Λ : Matrix (Fin 1) (Fin 1) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    hartmanRate Λ x = Λ 0 0 ∧ hartmanSize Λ x = 1 ∧ hartmanOmegaSet Λ x = {x} := by
  obtain ⟨hΛ_pos, hflow, htraj, homega, _⟩ := hartmanGrobman_dim_one hΛ hx
  have hu_lim : Tendsto (fun t : ℝ ↦
      ‖(Real.exp (Λ 0 0 * t) / t ^ (1 - 1)) • linearDriftFlow Λ t x -
        realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ)) t‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun t ↦ ?_
    rw [Nat.sub_self, pow_zero, div_one, hflow t, htraj t, smul_smul, ← Real.exp_add,
      show Λ 0 0 * t + -(Λ 0 0) * t = 0 by ring, Real.exp_zero, one_smul, sub_self, norm_zero]
  have hu_bdd : ∃ c B : ℝ, 0 < c ∧ ∀ t ≥ 0,
      c ≤ ‖realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ)) t‖ ∧
      ‖realModeTrajectory (fun _ : Fin 1 ↦ 0) (fun _ i ↦ (x i : ℂ)) t‖ ≤ B :=
    ⟨‖x‖, ‖x‖, norm_pos_iff.mpr hx, fun t _ ↦ by rw [htraj t]; exact ⟨le_rfl, le_rfl⟩⟩
  exact ⟨hartmanRate_unique hΛ hx hΛ_pos le_rfl hu_lim hu_bdd,
    hartmanSize_unique hΛ hx hΛ_pos le_rfl hu_lim hu_bdd,
    (hartmanOmegaSet_eq_of_tendsto hΛ hx hΛ_pos le_rfl hu_lim hu_bdd).trans homega⟩

end SpectralParameters

/-! ### 2. Shared Filter Perturbation & Compactness Helpers -/

section FilterHelpers

private lemma nhdsGT_zero_neBot : (𝓝[>] (0 : ℝ)).NeBot :=
  nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩

/-- Equality of real `liminf` and `limsup` under an asymptotically vanishing absolute perturbation
for functions eventually taking values in a closed bounded interval. -/
theorem liminf_and_limsup_eq_of_tendsto_abs_sub {α : Type*} {l : Filter α} [l.NeBot]
    {f g : α → ℝ} {a b : ℝ}
    (hf : ∀ᶠ x in l, f x ∈ Icc a b) (hg : ∀ᶠ x in l, g x ∈ Icc a b)
    (hdiff : Tendsto (fun x ↦ |f x - g x|) l (𝓝 0)) :
    Filter.liminf f l = Filter.liminf g l ∧ Filter.limsup f l = Filter.limsup g l := by
  have hfg : Tendsto (fun x ↦ f x - g x) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff)
  have hgf : Tendsto (fun x ↦ g x - f x) l (𝓝 0) := by
    simpa only [neg_zero, neg_sub] using hfg.neg
  have hIcc0 : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  have hIfg := hfg.eventually hIcc0
  have hIgf := hgf.eventually hIcc0
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · simpa only [hgf.liminf_eq, add_zero, add_sub_cancel] using
      Filter.le_liminf_add_of_eventually_mem_Icc hf hIgf
  · simpa only [hfg.liminf_eq, add_zero, add_sub_cancel] using
      Filter.le_liminf_add_of_eventually_mem_Icc hg hIfg
  · simpa only [hfg.limsup_eq, add_zero, add_sub_cancel] using
      Filter.limsup_add_le_of_eventually_mem_Icc hg hIfg
  · simpa only [hgf.limsup_eq, add_zero, add_sub_cancel] using
      Filter.limsup_add_le_of_eventually_mem_Icc hf hIgf

/-- Invariance of `MapClusterPt` under an asymptotically vanishing absolute perturbation. -/
theorem mapClusterPt_congr_of_tendsto_abs_sub {α : Type*} {l : Filter α}
    {f g : α → ℝ} {y : ℝ} (hdiff : Tendsto (fun x ↦ |f x - g x|) l (𝓝 0)) :
    MapClusterPt y l f ↔ MapClusterPt y l g := by
  have himp {u v : α → ℝ} (hd : Tendsto (fun x ↦ |u x - v x|) l (𝓝 0))
      (hu : MapClusterPt y l u) : MapClusterPt y l v := by
    rw [mapClusterPt_iff_frequently] at hu ⊢
    intro s hs; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ((hu (Metric.ball y (δ / 2)) (Metric.ball_mem_nhds y (half_pos hδ))).and_eventually
      (hd.eventually (gt_mem_nhds (half_pos hδ)))).mono fun x ⟨hux, hdx⟩ ↦ hball ?_
    rw [Metric.mem_ball, Real.dist_eq] at hux ⊢
    linarith [abs_sub_le (v x) (u x) y, abs_sub_comm (u x) (v x)]
  exact ⟨himp hdiff, himp (hdiff.congr fun x ↦ abs_sub_comm (f x) (g x))⟩

private lemma exists_seq_nhdsGT_zero_tendsto_of_mapClusterPt {f : ℝ → ℝ} {y : ℝ}
    (hy : MapClusterPt y (𝓝[>] (0 : ℝ)) f) :
    ∃ εn : ℕ → ℝ, (∀ n, 0 < εn n) ∧ Tendsto εn atTop (𝓝 0) ∧
      Tendsto (fun n ↦ f (εn n)) atTop (𝓝 y) := by
  have hpick : ∀ n : ℕ, ∃ ε : ℝ, (0 < ε ∧ ε < ((n : ℝ) + 1)⁻¹) ∧ |f ε - y| < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨ε, hεV, hεU⟩ := ((mapClusterPt_iff_frequently.mp hy _
        (Metric.ball_mem_nhds y hpos)).and_eventually (Ioo_mem_nhdsGT hpos)).exists
      exact ⟨ε, hεU, by simpa [Metric.mem_ball, Real.dist_eq] using hεV⟩
  choose εn hεn_range hεn_val using hpick
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨εn, fun n ↦ (hεn_range n).1,
    squeeze_zero (fun n ↦ (hεn_range n).1.le) (fun n ↦ (hεn_range n).2.le) hinv_zero,
    Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  filter_upwards [hinv_zero.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]; exact (hεn_val n).trans hn

/-- Any `𝓝[>] 0` cluster point of $\varepsilon \mapsto \Phi(p_\varepsilon \cdot v(t_\varepsilon;
x))$ is attained at some element $v \in \omega(x)$ when $\Phi$ is continuous. -/
theorem exists_mem_omegaLimitSet_eq_of_mapClusterPt {m : ℕ}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) {tf p : ℝ → ℝ} {c₀ : ℝ}
    (htf : Tendsto tf (𝓝[>] (0 : ℝ)) atTop) (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 c₀))
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : Continuous Φ)
    {y : ℝ} (hy : MapClusterPt y (𝓝[>] (0 : ℝ))
      (fun ε ↦ Φ (p ε • hartmanTrajectory Λ x (tf ε)))) :
    ∃ v ∈ hartmanOmegaSet Λ x, Φ (c₀ • v) = y := by
  obtain ⟨_, B, _, _, hB⟩ := exists_pos_bounds_hartmanTrajectory hΛ hx
  obtain ⟨εn, hε_pos, hε_lim, hval_lim⟩ := exists_seq_nhdsGT_zero_tendsto_of_mapClusterPt hy
  obtain ⟨φ, v, hv_mem, hφ_mono, hv_lim⟩ := exists_subseq_tendsto_omegaLimitSet_of_bounded
    (Eventually.of_forall fun t ↦ (hB t).2) htf hε_pos hε_lim
  have hεφ_nhds : Tendsto (fun k ↦ εn (φ k)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim.comp hφ_mono.tendsto_atTop,
      Eventually.of_forall fun k ↦ hε_pos (φ k)⟩
  have hΦ_lim := (hΦ.tendsto (c₀ • v)).comp ((hp.comp hεφ_nhds).smul hv_lim)
  exact ⟨v, mem_hartmanOmegaSet_iff.mpr (mem_omegaLimitSet_iff.mp hv_mem),
    tendsto_nhds_unique hΦ_lim (hval_lim.comp hφ_mono.tendsto_atTop)⟩

/-- Attainment of `liminf` and `limsup` as $\varepsilon \to 0^+$ at elements $\check{v}, \hat{v}
\in \omega(x)$ for any continuous functional $\Phi$ along $p_\varepsilon \cdot v(t_\varepsilon;
x)$. -/
theorem exists_liminf_and_limsup_eq_in_omegaSet {m : ℕ}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) {tf p : ℝ → ℝ} {c₀ : ℝ}
    (htf : Tendsto tf (𝓝[>] (0 : ℝ)) atTop) (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 c₀))
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : Continuous Φ)
    {a b : ℝ} (hIcc : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Φ (p ε • hartmanTrajectory Λ x (tf ε)) ∈ Icc a b) :
    (∃ vCheck ∈ hartmanOmegaSet Λ x,
      Filter.liminf (fun ε ↦ Φ (p ε • hartmanTrajectory Λ x (tf ε))) (𝓝[>] (0 : ℝ)) =
        Φ (c₀ • vCheck)) ∧
    (∃ vHat ∈ hartmanOmegaSet Λ x,
      Filter.limsup (fun ε ↦ Φ (p ε • hartmanTrajectory Λ x (tf ε))) (𝓝[>] (0 : ℝ)) =
        Φ (c₀ • vHat)) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_zero_neBot
  obtain ⟨vC, hvC, hC⟩ := exists_mem_omegaLimitSet_eq_of_mapClusterPt hΛ hx htf hp hΦ
    (MapClusterPt.liminf (Filter.isCoboundedUnder_ge_of_eventually_mem_Icc hIcc)
      (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hIcc))
  obtain ⟨vH, hvH, hH⟩ := exists_mem_omegaLimitSet_eq_of_mapClusterPt hΛ hx htf hp hΦ
    (MapClusterPt.limsup (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hIcc)
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hIcc))
  exact ⟨⟨vC, hvC, hC.symm⟩, ⟨vH, hvH, hH.symm⟩⟩

/-- Converse cluster-point realization: when $t_\varepsilon$ is continuous on $(0, \delta)$, every
$v \in \omega(x)$ yields a `𝓝[>] 0` cluster point $\Phi(c_0 v)$. -/
theorem mapClusterPt_of_mem_omegaLimitSet_of_continuousOn {m : ℕ}
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    {tf p : ℝ → ℝ} {c₀ δ : ℝ} (hδ : 0 < δ)
    (htf : Tendsto tf (𝓝[>] (0 : ℝ)) atTop) (htf_cont : ContinuousOn tf (Ioo 0 δ))
    (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 c₀))
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : Continuous Φ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ hartmanOmegaSet Λ x) :
    MapClusterPt (Φ (c₀ • v)) (𝓝[>] (0 : ℝ))
      (fun ε ↦ Φ (p ε • hartmanTrajectory Λ x (tf ε))) := by
  obtain ⟨tn, htn_top, htn_lim⟩ := mem_omegaLimitSet_iff_exists_seq.mp
    (mem_omegaLimitSet_iff.mpr (mem_hartmanOmegaSet_iff.mp hv))
  have hreach : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < min δ (((k : ℝ) + 1)⁻¹) ∧
      ∃ n ≥ k, tf ε = tn n := fun k ↦ by
    set η : ℝ := min δ (((k : ℝ) + 1)⁻¹)
    have hη_pos : 0 < η := lt_min hδ (by positivity)
    set ε₁ : ℝ := η / 2
    have hε₁_pos : 0 < ε₁ := half_pos hη_pos
    have hε₁_lt : ε₁ < η := half_lt_self hη_pos
    obtain ⟨n, hnk, htn_gt⟩ :=
      ((eventually_ge_atTop k).and (htn_top.eventually (eventually_gt_atTop (tf ε₁)))).exists
    have hmem_nhds : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₁ := Ioo_mem_nhdsGT hε₁_pos
    obtain ⟨ε₀, hε₀_mem, htf_gt⟩ :=
      (hmem_nhds.and (htf.eventually (eventually_gt_atTop (tn n)))).exists
    have hsub : Icc ε₀ ε₁ ⊆ Ioo 0 δ := fun z ⟨hz₀, hz₁⟩ ↦
      ⟨hε₀_mem.1.trans_le hz₀, hz₁.trans_lt (hε₁_lt.trans_le (min_le_left _ _))⟩
    obtain ⟨ε, ⟨hε_lo, hε_hi⟩, htf_eq⟩ :=
      intermediate_value_Icc' hε₀_mem.2.le (htf_cont.mono hsub) ⟨htn_gt.le, htf_gt.le⟩
    exact ⟨ε, hε₀_mem.1.trans_le hε_lo, hε_hi.trans_lt hε₁_lt, n, hnk, htf_eq⟩
  choose εk hεk_pos hεk_lt nk hnk_ge htf_eq using hreach
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hεk_nhds : Tendsto εk atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun k ↦ (hεk_pos k).le)
      (fun k ↦ (hεk_lt k).le.trans (min_le_right _ _)) hinv_zero,
      Eventually.of_forall hεk_pos⟩
  have hv_lim : Tendsto (fun k ↦ hartmanTrajectory Λ x (tf (εk k))) atTop (𝓝 v) :=
    (htn_lim.comp (tendsto_atTop_mono hnk_ge tendsto_id)).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [htf_eq k]
  have hΦ_lim : Tendsto ((fun ε ↦ Φ (p ε • hartmanTrajectory Λ x (tf ε))) ∘ εk)
      atTop (𝓝 (Φ (c₀ • v))) :=
    (hΦ.tendsto (c₀ • v)).comp ((hp.comp hεk_nhds).smul hv_lim)
  exact (mapClusterPt_comp.mp hΦ_lim.mapClusterPt).mono hεk_nhds

/-- Asymptotic equivalence in Euclidean norm between the rescaled linear drift flow and the scaled
oscillatory mode vector along $t_\varepsilon = t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon$
(`foup_arxiv.tex`, equations `\label{ec:eque}`–`\label{ec:2}`). -/
theorem tendsto_drift_sub_mode_norm_zero {m : ℕ} {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {σ wF : ℝ → ℝ} {w : ℝ} (hσ : IsAsymptoticCutoffScale σ)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let tf := fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε
    let q := fun ε ↦ tf ε ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * tf ε) /
      (ε * σ (tf ε))
    Tendsto (fun ε ↦
      ‖(ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x - q ε • hartmanTrajectory Λ x (tf ε)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro tf q
  have htf_top : Tendsto tf (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r
  have hprod : Tendsto (fun ε ↦
      |q ε| * ‖(Real.exp (hartmanRate Λ x * tf ε) / tf ε ^ (hartmanSize Λ x - 1)) •
        linearDriftFlow Λ (tf ε) x - hartmanTrajectory Λ x (tf ε)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul := ((continuous_abs.tendsto _).comp
        (tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r)).mul
      ((tendsto_norm_linearDriftFlow_sub_hartmanTrajectory hΛ hx).comp htf_top)
    rw [mul_zero] at hmul; exact hmul
  refine hprod.congr' ?_
  filter_upwards [htf_top.eventually_gt_atTop (0 : ℝ)] with ε ht_pos
  have htf_pos : 0 < tf ε := ht_pos
  have hfac : (ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x -
      q ε • hartmanTrajectory Λ x (tf ε) =
      q ε • ((Real.exp (hartmanRate Λ x * tf ε) / tf ε ^ (hartmanSize Λ x - 1)) •
        linearDriftFlow Λ (tf ε) x - hartmanTrajectory Λ x (tf ε)) := by
    rw [smul_sub, smul_smul]; congr 2; dsimp only [q]; rw [neg_mul, Real.exp_neg]
    field_simp [htf_pos.ne', (Real.exp_pos (hartmanRate Λ x * tf ε)).ne']
  rw [hfac, norm_smul, Real.norm_eq_abs]

/-- Divergence $e^{-\lambda r w} \to +\infty$ as $r \to -\infty$ when $\lambda, w > 0$. -/
theorem tendsto_exp_neg_rate_atBot {lam w : ℝ} (hlam : 0 < lam) (hw : 0 < w) :
    Tendsto (fun r : ℝ ↦ Real.exp (-lam * r * w)) atBot atTop := by
  have harg : Tendsto (fun r : ℝ ↦ (-lam * w) * r) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg (by nlinarith)
  exact (Real.tendsto_exp_atTop.comp harg).congr fun r ↦ by
    dsimp only [Function.comp_apply, id_eq]; congr 1; ring

/-- Decay $e^{-\lambda r w} \to 0$ as $r \to +\infty$ when $\lambda, w > 0$. -/
theorem tendsto_exp_neg_rate_atTop {lam w : ℝ} (hlam : 0 < lam) (hw : 0 < w) :
    Tendsto (fun r : ℝ ↦ Real.exp (-lam * r * w)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (mul_pos hlam hw)))).congr
    fun r ↦ by dsimp only [Function.comp_apply, id_eq]; congr 1; ring

/-- Pushforward law identity for $((\varepsilon \sigma_t)^{-1} X^\varepsilon_t)$ under
`HasLinearProcessLaw`. -/
theorem map_rescaled_linear_process {m : ℕ} {ΩX ΩS : Type*}
    [MeasurableSpace ΩX] [MeasurableSpace ΩS]
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)} {σ : ℝ → ℝ}
    (hLaw : HasLinearProcessLaw Λ x PX X PS S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hX : AEMeasurable (X ε t) PX) (hS : AEMeasurable (S t) PS) :
    PX.map (fun ω ↦ (ε * σ t)⁻¹ • X ε t ω) =
      PS.map (fun ω ↦ (ε * σ t)⁻¹ • linearDriftFlow Λ t x + (σ t)⁻¹ • S t ω) := by
  have hlin : AEMeasurable (fun ω ↦ linearDriftFlow Λ t x + ε • S t ω) PS :=
    aemeasurable_const.add ((measurable_const_smul ε).comp_aemeasurable hS)
  have h1 : PX.map (fun ω ↦ (ε * σ t)⁻¹ • X ε t ω) =
      (PX.map (X ε t)).map ((ε * σ t)⁻¹ • ·) :=
    (AEMeasurable.map_map_of_aemeasurable
      (measurable_const_smul (ε * σ t)⁻¹).aemeasurable hX).symm
  have h2 : PS.map (fun ω ↦ (ε * σ t)⁻¹ • (linearDriftFlow Λ t x + ε • S t ω)) =
      (PS.map (fun ω ↦ linearDriftFlow Λ t x + ε • S t ω)).map ((ε * σ t)⁻¹ • ·) :=
    (AEMeasurable.map_map_of_aemeasurable
      (measurable_const_smul (ε * σ t)⁻¹).aemeasurable hlin).symm
  rw [h1, (hasLinearProcessLaw_iff.mp hLaw) ε hε t ht, ← h2]
  congr 1; ext ω
  rw [smul_add, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]

end FilterHelpers

/-! ### 3. Multivariate Total Variation Cut-Off (Theorems 3.2 and 3.4) -/

section MultivariateTV

variable {m : ℕ} {ΩX ΩS ΩZ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩS] [MeasurableSpace ΩZ]

/-- Rescaled multivariate total variation discrepancy
$\mathrm{d}_{\mathrm{TV}}(X^\varepsilon_t / (\varepsilon \sigma_t), Z)$ (`foup_arxiv.tex`,
equation `\label{eq:cero}`). -/
def multivariateTvDiscrepancy (PX : Measure ΩX) (X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m))
    (PZ : Measure ΩZ) (Z : ΩZ → EuclideanSpace ℝ (Fin m)) (σ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  rvTvDist PX (fun ω ↦ (ε * σ t)⁻¹ • X ε t ω) PZ Z

theorem multivariateTvDiscrepancy_def (PX : Measure ΩX) (X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m))
    (PZ : Measure ΩZ) (Z : ΩZ → EuclideanSpace ℝ (Fin m)) (σ : ℝ → ℝ) (ε t : ℝ) :
    multivariateTvDiscrepancy PX X PZ Z σ ε t =
      rvTvDist PX (fun ω ↦ (ε * σ t)⁻¹ • X ε t ω) PZ Z := by rfl

/-- Linear-law rewriting $\mathrm{d}_{\mathrm{TV}}(X^\varepsilon_t / (\varepsilon \sigma_t), Z)
= \mathrm{d}_{\mathrm{TV}}((\varepsilon \sigma_t)^{-1} e^{-\Lambda t} x + \sigma_t^{-1} S_t, Z)$
(`foup_arxiv.tex`, equation `\label{eq:cero}`). -/
theorem multivariateTvDiscrepancy_eq_drift_add_noise {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)} {PZ : Measure ΩZ}
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} {σ : ℝ → ℝ}
    (hLaw : HasLinearProcessLaw Λ x PX X PS S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hX : AEMeasurable (X ε t) PX) (hS : AEMeasurable (S t) PS) :
    multivariateTvDiscrepancy PX X PZ Z σ ε t =
      rvTvDist PS (fun ω ↦ (ε * σ t)⁻¹ • linearDriftFlow Λ t x + (σ t)⁻¹ • S t ω) PZ Z := by
  rw [multivariateTvDiscrepancy_def]
  exact rvTvDist_congr_law (map_rescaled_linear_process hLaw hε ht hX hS) rfl

/-- Triangle-inequality reduction bounding the discrepancy between the rescaled process and the
shifted limiting random vector by $\mathrm{d}_{\mathrm{TV}}(\sigma_t^{-1} S_t, Z)$
(`foup_arxiv.tex`, equations `\label{equ0}`–`\label{equ1}`). -/
theorem abs_multivariateTvDiscrepancy_sub_drift_shift_le {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsFiniteMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsFiniteMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)} {σ : ℝ → ℝ}
    (hLaw : HasLinearProcessLaw Λ x PX X PS S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hX : AEMeasurable (X ε t) PX) (hS : AEMeasurable (S t) PS) (hZ : AEMeasurable Z PZ) :
    |multivariateTvDiscrepancy PX X PZ Z σ ε t -
      rvTvDist PZ (fun ω ↦ (ε * σ t)⁻¹ • linearDriftFlow Λ t x + Z ω) PZ Z| ≤
      rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z := by
  rw [multivariateTvDiscrepancy_eq_drift_add_noise hLaw hε ht hX hS]
  set v := (ε * σ t)⁻¹ • linearDriftFlow Λ t x
  have hSm : AEMeasurable (fun ω ↦ (σ t)⁻¹ • S t ω) PS :=
    (measurable_const_smul (σ t)⁻¹).comp_aemeasurable hS
  have hshift : rvTvDist PS (fun ω ↦ v + (σ t)⁻¹ • S t ω) PZ (fun ω ↦ v + Z ω) =
      rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z := by
    rw [rvTvDist_const_add hSm hZ v v, sub_self]; simp
  have hup := rvTvDist_triangle PS (fun ω ↦ v + (σ t)⁻¹ • S t ω) PZ (fun ω ↦ v + Z ω) PZ Z
  have hlo := rvTvDist_triangle PZ (fun ω ↦ v + Z ω) PS (fun ω ↦ v + (σ t)⁻¹ • S t ω) PZ Z
  rw [hshift] at hup; rw [rvTvDist_comm PZ (fun ω ↦ v + Z ω) PS, hshift] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reduction of `liminf` and `limsup` along any diverging time scale $t_\varepsilon \to +\infty$
from the rescaled process to the deterministic drift shift of $Z$. -/
theorem liminf_and_limsup_multivariateTvDiscrepancy_eq_drift_shift {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {PX : Measure ΩX} [IsProbabilityMeasure PX]
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {PS : Measure ΩS} [IsProbabilityMeasure PS]
    {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)} {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} {σ tf : ℝ → ℝ}
    (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) PS) (hZ_meas : AEMeasurable Z PZ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (htf : Tendsto tf (𝓝[>] (0 : ℝ)) atTop) :
    Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε)) (𝓝[>] (0 : ℝ)) =
      Filter.liminf (fun ε ↦
        rvTvDist PZ (fun ω ↦ (ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x + Z ω) PZ Z)
        (𝓝[>] (0 : ℝ)) ∧
    Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε)) (𝓝[>] (0 : ℝ)) =
      Filter.limsup (fun ε ↦
        rvTvDist PZ (fun ω ↦ (ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x + Z ω) PZ Z)
        (𝓝[>] (0 : ℝ)) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_zero_neBot
  have hdiff : Tendsto (fun ε ↦
      |multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε) -
        rvTvDist PZ (fun ω ↦ (ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x + Z ω) PZ Z|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ (hS.comp htf)
    filter_upwards [self_mem_nhdsWithin, htf.eventually_ge_atTop (0 : ℝ)] with ε hε htf0
    exact abs_multivariateTvDiscrepancy_sub_drift_shift_le (σ := σ) hLaw hε htf0
      (hX ε hε (tf ε) htf0) (hS_meas (tf ε) htf0) hZ_meas
  have hIcc₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, htf.eventually_ge_atTop (0 : ℝ)] with ε hε htf0
    rw [multivariateTvDiscrepancy_def]
    exact ⟨rvTvDist_nonneg _ _ _ _,
      rvTvDist_le_one PX ((measurable_const_smul _).comp_aemeasurable (hX ε hε (tf ε) htf0))
        PZ hZ_meas⟩
  have hIcc₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rvTvDist PZ (fun ω ↦ (ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x + Z ω) PZ Z ∈
        Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ ↦ ⟨rvTvDist_nonneg _ _ _ _,
      rvTvDist_le_one PZ ((measurable_const_add _).comp_aemeasurable hZ_meas) PZ hZ_meas⟩
  exact liminf_and_limsup_eq_of_tendsto_abs_sub hIcc₁ hIcc₂ hdiff

/-- Triangle-inequality perturbation bound replacing the drift shift $(\varepsilon \sigma_t)^{-1}
e^{-\Lambda t} x$ by the scaled oscillatory mode vector
(`foup_arxiv.tex`, equations `\label{des1}`–`\label{ec:eque}`). -/
theorem abs_rvTvDist_mode_shift_sub_drift_shift_le (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (PZ : Measure ΩZ) [IsFiniteMeasure PZ]
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} (hZ : AEMeasurable Z PZ) (σ : ℝ → ℝ) (ε t : ℝ) :
    |rvTvDist PZ (fun ω ↦
        (t ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * t) / (ε * σ t)) •
          hartmanTrajectory Λ x t + Z ω) PZ Z -
      rvTvDist PZ (fun ω ↦ (ε * σ t)⁻¹ • linearDriftFlow Λ t x + Z ω) PZ Z| ≤
      rvTvDist PZ (fun ω ↦
        ((ε * σ t)⁻¹ • linearDriftFlow Λ t x -
          (t ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * t) / (ε * σ t)) •
            hartmanTrajectory Λ x t) + Z ω) PZ Z := by
  set u := (ε * σ t)⁻¹ • linearDriftFlow Λ t x
  set v := (t ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * t) / (ε * σ t)) •
    hartmanTrajectory Λ x t
  have h1 := rvTvDist_triangle PZ (fun ω ↦ u + Z ω) PZ (fun ω ↦ v + Z ω) PZ Z
  have h2 := rvTvDist_triangle PZ (fun ω ↦ v + Z ω) PZ (fun ω ↦ u + Z ω) PZ Z
  rw [rvTvDist_const_add hZ hZ u v] at h1
  rw [rvTvDist_comm PZ (fun ω ↦ v + Z ω) PZ (fun ω ↦ u + Z ω), rvTvDist_const_add hZ hZ u v] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_abs_multivariateTv_sub_mode_shift {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsFiniteMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsFiniteMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) PS) (hZ_meas : AEMeasurable Z PZ)
    (hZ_ac : PZ.map Z ≪ volume) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let tf := fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε
    let p := fun ε ↦ tf ε ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * tf ε) /
      (ε * σ (tf ε))
    Tendsto (fun ε ↦
      |multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε) -
        rvTvDist PZ (fun ω ↦ p ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro tf p
  have htf_top : Tendsto tf (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r
  have hvec_diff : Tendsto (fun ε ↦
      ‖((ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x -
        p ε • hartmanTrajectory Λ x (tf ε)) - (0 : EuclideanSpace ℝ (Fin m))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_zero] using tendsto_drift_sub_mode_norm_zero hΛ hx hσ hw r
  have hmode_err : Tendsto (fun ε ↦
      rvTvDist PZ (fun ω ↦ ((ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x -
          p ε • hartmanTrajectory Λ x (tf ε)) + Z ω) PZ Z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add, rvTvDist_self] using tendsto_rvTvDist_const_add hZ_meas hZ_ac hvec_diff
  have hsum_lim : Tendsto (fun ε ↦
      rvTvDist PS (fun ω ↦ (σ (tf ε))⁻¹ • S (tf ε) ω) PZ Z +
      rvTvDist PZ (fun ω ↦ ((ε * σ (tf ε))⁻¹ • linearDriftFlow Λ (tf ε) x -
          p ε • hartmanTrajectory Λ x (tf ε)) + Z ω) PZ Z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hS.comp htf_top).add hmode_err; rw [add_zero] at h; exact h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum_lim
  filter_upwards [self_mem_nhdsWithin, htf_top.eventually_ge_atTop (0 : ℝ)] with ε hε htf0
  have h1 := abs_multivariateTvDiscrepancy_sub_drift_shift_le (σ := σ) hLaw hε htf0
    (hX ε hε (tf ε) htf0) (hS_meas (tf ε) htf0) hZ_meas
  have h2 := abs_rvTvDist_mode_shift_sub_drift_shift_le Λ x PZ hZ_meas σ ε (tf ε)
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Reduction of `liminf` and `limsup` along $t_\varepsilon = t^{\mathsf{cut}}_\varepsilon
+ r w_\varepsilon$ to the oscillatory mode shift $v_\varepsilon(t_\varepsilon; x) + Z$. -/
theorem liminf_and_limsup_multivariateTvDiscrepancy_eq_mode_shift {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} [IsProbabilityMeasure PX] {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) PS) (hZ_meas : AEMeasurable Z PZ)
    (hZ_ac : PZ.map Z ≪ volume) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let tf := fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε
    let p := fun ε ↦ tf ε ^ (hartmanSize Λ x - 1) * Real.exp (-hartmanRate Λ x * tf ε) /
      (ε * σ (tf ε))
    Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε)) (𝓝[>] (0 : ℝ)) =
      Filter.liminf (fun ε ↦
        rvTvDist PZ (fun ω ↦ p ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z) (𝓝[>] (0 : ℝ)) ∧
    Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε)) (𝓝[>] (0 : ℝ)) =
      Filter.limsup (fun ε ↦
        rvTvDist PZ (fun ω ↦ p ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z) (𝓝[>] (0 : ℝ)) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_zero_neBot
  intro tf p
  have htf_top := tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r
  have hdiff := tendsto_abs_multivariateTv_sub_mode_shift hΛ hx hX hS_meas hZ_meas hZ_ac hσ
    hLaw hS hw r
  have hIcc₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      multivariateTvDiscrepancy PX X PZ Z σ ε (tf ε) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, htf_top.eventually_ge_atTop (0 : ℝ)] with ε hε htf0
    rw [multivariateTvDiscrepancy_def]
    exact ⟨rvTvDist_nonneg _ _ _ _,
      rvTvDist_le_one PX ((measurable_const_smul _).comp_aemeasurable (hX ε hε (tf ε) htf0))
        PZ hZ_meas⟩
  have hIcc₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rvTvDist PZ (fun ω ↦ p ε • hartmanTrajectory Λ x (tf ε) + Z ω) PZ Z ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ ↦ ⟨rvTvDist_nonneg _ _ _ _,
      rvTvDist_le_one PZ ((measurable_const_add _).comp_aemeasurable hZ_meas) PZ hZ_meas⟩
  exact liminf_and_limsup_eq_of_tendsto_abs_sub hIcc₁ hIcc₂ hdiff

private lemma continuous_rvTvDist_shift {PZ : Measure ΩZ} [IsFiniteMeasure PZ]
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} (hZ_meas : AEMeasurable Z PZ) (hZ_ac : PZ.map Z ≪ volume) :
    Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ rvTvDist PZ (fun ω ↦ u + Z ω) PZ Z := by
  have : IsFiniteMeasure (PZ.map Z) := Measure.isFiniteMeasure_map PZ Z
  refine (continuous_probTvDist_map_add_left hZ_ac).congr fun u ↦ ?_
  rw [rvTvDist_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_const_add u).aemeasurable hZ_meas]
  rfl

private lemma rvTvDist_const_add_pos_of_ne_zero {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {Z : ΩZ → EuclideanSpace ℝ (Fin m)} (hZ : AEMeasurable Z PZ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    0 < rvTvDist PZ (fun ω ↦ u + Z ω) PZ Z := by
  refine (rvTvDist_nonneg _ _ _ _).lt_of_ne' fun h0 ↦ hu ?_
  have : IsFiniteMeasure (PZ.map fun ω ↦ u + Z ω) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (PZ.map Z) := Measure.isFiniteMeasure_map _ _
  rw [rvTvDist_def, probTvDist_def, mul_eq_zero, MeasureTheory.tvDist_eq_zero_iff] at h0
  have heq := h0.resolve_left (by norm_num)
  have hw1 := rvWassersteinDist_const_add_self (le_rfl : (1 : ℝ) ≤ 1) hZ u
  rw [rvWassersteinDist_congr_law heq rfl, rvWassersteinDist_self] at hw1
  exact norm_eq_zero.mp hw1.symm

/-- Window cut-off convergence in the total variation distance (`foup_arxiv.tex`, Theorem 3.2,
Appendix A): for every shift $r \in \mathbb{R}$, the `liminf` and
`limsup` along $t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon$ are attained at elements
$\check{v}, \hat{v} \in \omega(x)$, with left window limit $1$ as $r \to -\infty$ and right
window limit $0$ as $r \to +\infty$. -/
theorem window_cutoff_tv {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} [IsProbabilityMeasure PX] {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) PS) (hZ_meas : AEMeasurable Z PZ)
    (hZ_ac : PZ.map Z ≪ volume) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
      (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
      (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) := by
  have hΦ_cont := continuous_rvTvDist_shift hZ_meas hZ_ac
  have hrep : ∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ x,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vCheck + Z ω) PZ Z) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ x,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
              Real.exp (-hartmanRate Λ x * r * w)) • vHat + Z ω) PZ Z) := fun r ↦ by
    obtain ⟨hinf_eq, hsup_eq⟩ := liminf_and_limsup_multivariateTvDiscrepancy_eq_mode_shift
      hΛ hx hX hS_meas hZ_meas hZ_ac hσ hLaw hS hw r
    have hIcc : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        rvTvDist PZ (fun ω ↦
          ((multivariateCutoffTime Λ x σ ε + r * wF ε) ^ (hartmanSize Λ x - 1) *
            Real.exp (-hartmanRate Λ x * (multivariateCutoffTime Λ x σ ε + r * wF ε)) /
            (ε * σ (multivariateCutoffTime Λ x σ ε + r * wF ε))) •
            hartmanTrajectory Λ x (multivariateCutoffTime Λ x σ ε + r * wF ε) + Z ω) PZ Z ∈
          Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun _ ↦ ⟨rvTvDist_nonneg _ _ _ _,
        rvTvDist_le_one PZ ((measurable_const_add _).comp_aemeasurable hZ_meas) PZ hZ_meas⟩
    obtain ⟨⟨vC, hvC, hC⟩, ⟨vH, hvH, hH⟩⟩ := exists_liminf_and_limsup_eq_in_omegaSet hΛ hx
      (tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r)
      (tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r) hΦ_cont hIcc
    exact ⟨⟨vC, hvC, hinf_eq.trans hC⟩, ⟨vH, hvH, hsup_eq.trans hH⟩⟩
  have hlam_pos := hartmanRate_pos hΛ hx
  have hzpow_pos : 0 < (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) := zpow_pos hlam_pos _
  obtain ⟨c, B, hc, _, hbounds⟩ := exists_pos_bounds_hartmanOmegaSet hΛ hx
  refine ⟨hrep, ?_, ?_⟩
  · choose vCheck hvCheck hvCheck_eq using fun r ↦ (hrep r).1
    have hnorm_top : Tendsto (fun r : ℝ ↦
        ‖((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w)) • vCheck r‖) atBot atTop := by
      refine tendsto_atTop_mono (fun r ↦ ?_)
        ((tendsto_exp_neg_rate_atBot hlam_pos hw_pos).const_mul_atTop (mul_pos hzpow_pos hc))
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hzpow_pos.le (Real.exp_nonneg _))]
      have hv_ge := (hbounds (vCheck r) (hvCheck r)).1
      nlinarith [mul_pos hzpow_pos (Real.exp_pos (-hartmanRate Λ x * r * w))]
    exact (tendsto_rvTvDist_const_add_atTop hZ_meas hnorm_top).congr fun r ↦ (hvCheck_eq r).symm
  · choose vHat hvHat hvHat_eq using fun r ↦ (hrep r).2
    have hnorm_zero : Tendsto (fun r : ℝ ↦
        ‖((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w)) • vHat r - (0 : EuclideanSpace ℝ (Fin m))‖)
        atTop (𝓝 0) := by
      have htop_lim : Tendsto (fun r : ℝ ↦
          ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) * B) *
            Real.exp (-hartmanRate Λ x * r * w)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_exp_neg_rate_atTop hlam_pos hw_pos).const_mul
          ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) * B)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) htop_lim
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (mul_nonneg hzpow_pos.le (Real.exp_nonneg _))]
      have hv_le := (hbounds (vHat r) (hvHat r)).2
      nlinarith [mul_pos hzpow_pos (Real.exp_pos (-hartmanRate Λ x * r * w))]
    simpa only [zero_add, rvTvDist_self] using
      (tendsto_rvTvDist_const_add hZ_meas hZ_ac hnorm_zero).congr fun r ↦ (hvHat_eq r).symm

/-- Exact cluster-point set equality in total variation along $t^{\mathsf{cut}}_\varepsilon
+ r w_\varepsilon$ when the window time map is continuous on $(0, \delta)$
(`foup_arxiv.tex`, Appendix A, lines 1110–1116). -/
theorem setOf_mapClusterPt_multivariateTvDiscrepancy {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w δ : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) PS) (hZ_meas : AEMeasurable Z PZ)
    (hZ_ac : PZ.map Z ≪ volume) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (hδ : 0 < δ)
    (htf_cont : ∀ r : ℝ,
      ContinuousOn (fun ε ↦ multivariateCutoffTime Λ x σ ε + r * wF ε) (Ioo 0 δ))
    (r : ℝ) :
    {y : ℝ | MapClusterPt y (𝓝[>] (0 : ℝ))
      (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
        (multivariateCutoffTime Λ x σ ε + r * wF ε))} =
      (fun v ↦ rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w)) • v + Z ω) PZ Z) '' hartmanOmegaSet Λ x := by
  have hdiff := tendsto_abs_multivariateTv_sub_mode_shift hΛ hx hX hS_meas hZ_meas hZ_ac hσ
    hLaw hS hw r
  have hΦ_cont := continuous_rvTvDist_shift hZ_meas hZ_ac
  ext y; rw [mem_ofPred_eq, mapClusterPt_congr_of_tendsto_abs_sub hdiff, mem_image]
  refine ⟨fun hy ↦ exists_mem_omegaLimitSet_eq_of_mapClusterPt hΛ hx
      (tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r)
      (tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r) hΦ_cont hy,
    fun ⟨v, hv, hveq⟩ ↦ hveq ▸ mapClusterPt_of_mem_omegaLimitSet_of_continuousOn hδ
      (tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r) (htf_cont r)
      (tendsto_multivariateCutoff_prefactor hΛ hx hσ hw r) hΦ_cont hv⟩

/-- Profile cut-off characterization in the total variation distance (`foup_arxiv.tex`,
Theorem 3.4). -/
theorem profile_cutoff_tv_iff {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} [IsProbabilityMeasure PX] {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) PS) (hZ_meas : AEMeasurable Z PZ)
    (hZ_ac : PZ.map Z ≪ volume) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    (∀ r : ℝ, ∀ v ∈ hartmanOmegaSet Λ x,
      Tendsto (fun ε ↦ multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
            Real.exp (-hartmanRate Λ x * r * w)) • v + Z ω) PZ Z))) ↔
    (∀ ρ : ℝ, 0 < ρ → ∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x,
      rvTvDist PZ (fun ω ↦ ρ • v₁ + Z ω) PZ Z = rvTvDist PZ (fun ω ↦ ρ • v₂ + Z ω) PZ Z) := by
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
      window_cutoff_tv hΛ hx hX hS_meas hZ_meas hZ_ac hσ hLaw hS hw_pos hw
    obtain ⟨⟨vC, hvC, hC⟩, ⟨vH, hvH, hH⟩⟩ := hrep r
    set ρ : ℝ := (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
      Real.exp (-hartmanRate Λ x * r * w)
    have hρ_pos : 0 < ρ := mul_pos hzpow_pos (Real.exp_pos _)
    have htf_top := tendsto_multivariateCutoffTime_add_window_atTop hΛ hx hσ hw r
    have hIcc : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        multivariateTvDiscrepancy PX X PZ Z σ ε
          (multivariateCutoffTime Λ x σ ε + r * wF ε) ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, htf_top.eventually_ge_atTop (0 : ℝ)] with ε hε htf0
      rw [multivariateTvDiscrepancy_def]
      exact ⟨rvTvDist_nonneg _ _ _ _,
        rvTvDist_le_one PX ((measurable_const_smul _).comp_aemeasurable
          (hX ε hε (multivariateCutoffTime Λ x σ ε + r * wF ε) htf0)) PZ hZ_meas⟩
    exact tendsto_of_liminf_eq_limsup (hC.trans (hconst ρ hρ_pos vC hvC v hv))
      (hH.trans (hconst ρ hρ_pos vH hvH v hv))
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hIcc)
      (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hIcc)

/-- Bridge from Theorem 3.4 to `HasProfileCutoff` with asymptotic diameter `1`. -/
theorem hasProfileCutoff_multivariate_tv {Λ : Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hΛ : (-Λ).IsHurwitzStable) (hx : x ≠ 0)
    {PX : Measure ΩX} [IsProbabilityMeasure PX] {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} [IsProbabilityMeasure PS] {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {Z : ΩZ → EuclideanSpace ℝ (Fin m)}
    {σ wF : ℝ → ℝ} {w : ℝ} {v₀ : EuclideanSpace ℝ (Fin m)}
    (hX : ∀ ε > 0, ∀ t ≥ 0, AEMeasurable (X ε t) PX)
    (hS_meas : ∀ t ≥ 0, AEMeasurable (S t) PS) (hZ_meas : AEMeasurable Z PZ)
    (hZ_ac : PZ.map Z ≪ volume) (hσ : IsAsymptoticCutoffScale σ)
    (hLaw : HasLinearProcessLaw Λ x PX X PS S)
    (hS : Tendsto (fun t ↦ rvTvDist PS (fun ω ↦ (σ t)⁻¹ • S t ω) PZ Z) atTop (𝓝 0))
    (hw_pos : 0 < w) (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (hv₀ : v₀ ∈ hartmanOmegaSet Λ x)
    (hconst : ∀ ρ : ℝ, 0 < ρ → ∀ v₁ ∈ hartmanOmegaSet Λ x, ∀ v₂ ∈ hartmanOmegaSet Λ x,
      rvTvDist PZ (fun ω ↦ ρ • v₁ + Z ω) PZ Z = rvTvDist PZ (fun ω ↦ ρ • v₂ + Z ω) PZ Z) :
    HasProfileCutoff (multivariateTvDiscrepancy PX X PZ Z σ) (multivariateCutoffTime Λ x σ) wF
      (fun r ↦ rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
          Real.exp (-hartmanRate Λ x * r * w)) • v₀ + Z ω) PZ Z) 1 := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_zero_neBot
  have hprof := (profile_cutoff_tv_iff hΛ hx hX hS_meas hZ_meas hZ_ac hσ hLaw hS hw_pos hw).mpr
    hconst
  obtain ⟨_, hbot, htop⟩ :=
    window_cutoff_tv hΛ hx hX hS_meas hZ_meas hZ_ac hσ hLaw hS hw_pos hw
  have hzpow_pos : 0 < (hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) :=
    zpow_pos (hartmanRate_pos hΛ hx) _
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ zero_notMem_hartmanOmegaSet hΛ hx (h0 ▸ hv₀)
  have hpos : ∀ r : ℝ, 0 < rvTvDist PZ (fun ω ↦ ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
      Real.exp (-hartmanRate Λ x * r * w)) • v₀ + Z ω) PZ Z := fun r ↦
    rvTvDist_const_add_pos_of_ne_zero hZ_meas
      (smul_ne_zero (mul_pos hzpow_pos (Real.exp_pos _)).ne' hv₀_ne)
  have hP_cont : Continuous fun r : ℝ ↦ rvTvDist PZ (fun ω ↦
      ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w)) • v₀ + Z ω) PZ Z :=
    (continuous_rvTvDist_shift hZ_meas hZ_ac).comp
      ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).smul continuous_const)
  have hP_le : ∀ r : ℝ, ENNReal.ofReal (rvTvDist PZ (fun ω ↦
      ((hartmanRate Λ x) ^ (1 - (hartmanSize Λ x : ℤ)) *
        Real.exp (-hartmanRate Λ x * r * w)) • v₀ + Z ω) PZ Z) ≤ 1 := fun _ ↦ by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (rvTvDist_le_one PZ ((measurable_const_add _).comp_aemeasurable hZ_meas) PZ hZ_meas)
  rw [hasProfileCutoff_iff]
  exact ⟨hw.eventually (lt_mem_nhds hw_pos), tendsto_multivariateCutoffTime_atTop hΛ hx hσ,
    tendsto_window_div_multivariateCutoffTime hΛ hx hσ hw, hP_cont, hpos, hP_le,
    fun r ↦ hprof r v₀ hv₀, htop.congr fun r ↦ (hprof r v₀ hv₀).limsup_eq,
    by simpa only [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (hbot.congr fun r ↦ (hprof r v₀ hv₀).liminf_eq), zero_lt_one⟩

end MultivariateTV

/-- Mean of a multivariate linear process (`foup_arxiv.tex`, Section 3, line 416):
if $X^\varepsilon_t(x) \stackrel{\mathrm{Law}}{=} e^{-\Lambda t} x + \varepsilon S_t$ and
$\mathbb{E}[S_t] = 0$, then $\mathbb{E}[X^\varepsilon_t(x)] = e^{-\Lambda t} x$. -/
theorem integral_linearProcess_eq_linearDriftFlow {m : ℕ} {ΩX ΩS : Type*}
    [MeasurableSpace ΩX] [MeasurableSpace ΩS] {PX : Measure ΩX} {PS : Measure ΩS}
    [IsProbabilityMeasure PS] {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)} {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLinearProcessLaw Λ x PX X PS S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hX : AEMeasurable (X ε t) PX) (hS : Integrable (S t) PS)
    (hmean : ∫ ω, S t ω ∂PS = 0) :
    ∫ ω, X ε t ω ∂PX = linearDriftFlow Λ t x := by
  have hmap := (hasLinearProcessLaw_iff.mp hLaw) ε hε t ht
  have hf_meas : AEMeasurable (fun ω ↦ linearDriftFlow Λ t x + ε • S t ω) PS :=
    aemeasurable_const.add ((measurable_const_smul ε).comp_aemeasurable
      hS.aestronglyMeasurable.aemeasurable)
  have h1 : ∫ y, y ∂(PX.map (X ε t)) = ∫ ω, X ε t ω ∂PX :=
    integral_map hX aestronglyMeasurable_id
  have h2 : ∫ y, y ∂(PS.map (fun ω ↦ linearDriftFlow Λ t x + ε • S t ω)) =
      ∫ ω, (linearDriftFlow Λ t x + ε • S t ω) ∂PS :=
    integral_map hf_meas aestronglyMeasurable_id
  have h3 : ∫ ω, (linearDriftFlow Λ t x + ε • S t ω) ∂PS =
      (∫ _, linearDriftFlow Λ t x ∂PS) + ∫ ω, ε • S t ω ∂PS :=
    integral_add (integrable_const _) (by simpa only [Pi.smul_def] using hS.smul ε)
  rw [← h1, hmap, h2, h3, integral_const, integral_smul, hmean, smul_zero, add_zero]
  simp

end Papers.arxiv_2502_07911

end
