module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhentao He, Chao Ji, Yifan Tao,
"Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs",
arXiv:2507.01591 (v1), https://arxiv.org/abs/2507.01591v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_01591/README.md. -/

public import Papers.arxiv_2507_01591.EnergyCurve
public import Papers.arxiv_2507_01591.Examples
public import Papers.arxiv_2507_01591.Preliminaries

import Papers.arxiv_2507_01591.MinimizerExistence

/-!
# Main Theorems on Normalized Solutions to Lattice Nonlinear Schrödinger Equations

This module assembles and proves the main threshold dichotomy, subcritical existence, criticality
regime classification, Weinstein power-threshold formula, and concrete benchmark instantiations
from Sections 1 and 3 of Zhentao He, Chao Ji, and Yifan Tao, *Existence of normalized solutions to
nonlinear Schrödinger equations on lattice graphs* (`arXiv:2507.01591v1`), formalized in Lean with
standard axioms on $\mathbb{Z}^N$ (`Fin N → ℤ`).

## Main declarations

* `Papers.arxiv_2507_01591.minEnergy_sq_lt_zero_and_excitationThreshold_lt_of_supercriticalPoint`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_of_boundedCriticalRatio`,
  `Papers.arxiv_2507_01591.not_exists_minimizer_below_excitationThreshold_of_ray`,
  `Papers.arxiv_2507_01591.not_exists_minimizer_below_excitationThreshold_of_union`:
  excitation-threshold bounds
  $E_{\zeta^2} < 0$, $m^* < \zeta^2$, positivity $m^* > 0$ under bounded critical ratio at the
  origin, and non-achievement of $E_m$ for $0 < m < m^*$ under both radial and literal union strict
  monotonicity.
* `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_ray`,
  `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_union`: full eight-part ground-state
  energy curve and
  excitation-threshold dichotomy for general nonlinearities on $\mathbb{Z}^N$ ($N \ge 2$) under
  radial and literal union formulations of `(f₂)` and `(f₆)`.
* `Papers.arxiv_2507_01591.exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_ray`,
  `Papers.arxiv_2507_01591.exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_union`:
  existence of a
  finite threshold $m^* \in [0, \zeta^2)$ above which $E_m$ is achieved by a strictly positive
  discrete Schwarz-symmetric solution $(u, \lambda)$ of $(P_m)$.
* `Papers.arxiv_2507_01591.subcritical_minEnergy_strictAntiOn_and_minimizer`: $L^2$-subcritical
  strict negativity
  $E_m < 0$, strict decreasingness and continuity of $m \mapsto E_m$, and attainment by a strictly
  positive discrete Schwarz-symmetric solution of $(P_m)$ for every $m > 0$ without `(f₂)`.
* `Papers.arxiv_2507_01591.excitationThreshold_eq_zero_of_subcritical`,
  `Papers.arxiv_2507_01591.excitationThreshold_lt_top_of_existsSupercriticalPoint`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_of_critical`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_and_lt_top_of_critical`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_of_supercritical`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_and_lt_top_of_supercritical`: threshold
  classification across
  the general $L^2$-subcritical ($m^* = 0$), $L^2$-critical ($m^* > 0$), and $L^2$-supercritical
  ($m^* > 0$) regimes at the origin, with finiteness $m^* < +\infty$ under `(f₄)`.
* `Papers.arxiv_2507_01591.excitationThreshold_powerNonlinearity`,
  `Papers.arxiv_2507_01591.weinsteinQuotient_pos`: Weinstein's
  exact threshold identity $m^* = (\frac{p}{2} J^{p, N})^{2 / (p - 2)}$ for $f(t) = |t|^{p - 2} t$
  ($p > 2$) and strict positivity $J^{p, N} > 0$ for $N \ge 2$ and $p \ge 2 + 4 / N$.
* `Papers.arxiv_2507_01591.powerNonlinearity_critical_supercritical_dichotomy`,
  `Papers.arxiv_2507_01591.powerNonlinearity_subcritical_minimizer`,
  `Papers.arxiv_2507_01591.competingPowerNonlinearity_subcritical_minimizer`,
  `Papers.arxiv_2507_01591.combinedLogPowerNonlinearity_minimizer`,
  `Papers.arxiv_2507_01591.evenPowerNonlinearity_union_dichotomy`: concrete non-degenerate
  instantiations on
  $\mathbb{Z}^N$ ($N \ge 2$) for odd pure-power, competing non-`(f₂)` subcritical combined-power,
  logarithmic combined-power, and even pure-power nonlinearities across all regimes.

## Source correspondence

Corresponds to Sections 1 and 3 of `arXiv:2507.01591v1`:
* Lemma 3.5 (`\label{lemem}`, lines 666–673):
  `Papers.arxiv_2507_01591.minEnergy_sq_lt_zero_and_excitationThreshold_lt_of_supercriticalPoint`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_of_boundedCriticalRatio`,
  `Papers.arxiv_2507_01591.not_exists_minimizer_below_excitationThreshold_of_ray`,
  `Papers.arxiv_2507_01591.not_exists_minimizer_below_excitationThreshold_of_union`.
* Theorem 1.1 (`\label{th1}`, lines 319–332):
  `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_ray`,
  `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_union`.
* Corollary 1.2 (unlabeled, lines 343–345):
  `Papers.arxiv_2507_01591.exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_ray`,
  `Papers.arxiv_2507_01591.exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_union`.
* Theorem 1.3 (`\label{th2}`, lines 353–355 and 728–747):
  `Papers.arxiv_2507_01591.subcritical_minEnergy_strictAntiOn_and_minimizer`.
* General $L^2$-criticality regime classification (Section 1, lines 238–243):
  `Papers.arxiv_2507_01591.excitationThreshold_eq_zero_of_subcritical`,
  `Papers.arxiv_2507_01591.excitationThreshold_lt_top_of_existsSupercriticalPoint`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_of_critical`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_and_lt_top_of_critical`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_of_supercritical`,
  `Papers.arxiv_2507_01591.excitationThreshold_pos_and_lt_top_of_supercritical`.
  (Modeling note on lines 241–243: positivity $0 < m^*$ holds unconditionally on $\mathbb{Z}^N$
  for $N \ge 2$ whenever $\limsup_{t \to 0} F(t)/|t|^{2 + 4/N} < +\infty$, while finiteness
  $m^* < +\infty$ uses the attractive supercritical condition `ExistsSupercriticalPoint N f` so as
  to exclude nonpositive potentials such as $f \equiv 0$ where $m^* = +\infty$.)
* Weinstein's power-nonlinearity threshold formula (Section 1, lines 334–341) and concrete
  benchmark instantiations (lines 232–237, 312–315, 350–352):
  `Papers.arxiv_2507_01591.excitationThreshold_powerNonlinearity`,
  `Papers.arxiv_2507_01591.weinsteinQuotient_pos`,
  `Papers.arxiv_2507_01591.powerNonlinearity_critical_supercritical_dichotomy`,
  `Papers.arxiv_2507_01591.powerNonlinearity_subcritical_minimizer`,
  `Papers.arxiv_2507_01591.competingPowerNonlinearity_subcritical_minimizer`,
  `Papers.arxiv_2507_01591.combinedLogPowerNonlinearity_minimizer`,
  `Papers.arxiv_2507_01591.evenPowerNonlinearity_union_dichotomy`.

## Formalization Notes

* **Statement discrepancy in `(f₂)` and `(f₆)` (`arXiv:2507.01591v1`,
  Section 1, lines 301 & 305; Lemma 3.5(iii), line 719)**: As documented in
  `Papers.arxiv-2507.01591.Defs` and `Papers.arxiv-2507.01591.Examples`, odd pure-power
  nonlinearities satisfy radial ray-monotonicity (`Papers.arxiv_2507_01591.IsRayNonDecreasing`,
  `Papers.arxiv_2507_01591.IsRayStrictlyIncreasing`) rather than literal monotonicity on
  $(-\infty, 0) \cup
  (0, +\infty)$ (`Papers.arxiv_2507_01591.IsUnionNonDecreasing`,
  `Papers.arxiv_2507_01591.IsUnionStrictlyIncreasing`). Both the
  radial and literal union versions of Lemma 3.5(iii), Theorem 1.1, and Corollary 1.2 are proved in
  full below and instantiated on `Papers.arxiv_2507_01591.powerNonlinearity` and
  `Papers.arxiv_2507_01591.evenPowerNonlinearity`.-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal lp

namespace Papers.arxiv_2507_01591

open LatticeSobolev

/-! ### 1. Excitation-Threshold Bounds and Sub-Threshold Non-Achievement -/

section ThresholdBoundsAndNonAchievement

/-- If $N \ge 1$, $f \colon \mathbb{R} \to \mathbb{R}$ is continuous and satisfies
$\lim_{t \to 0} f(t)/t = 0$, and $\zeta > 0$ satisfies $F(\zeta) - 2 N \zeta^2 > 0$, then
$E_{\zeta^2} < 0$ and the excitation threshold satisfies $m^* < \zeta^2$. -/
theorem minEnergy_sq_lt_zero_and_excitationThreshold_lt_of_supercriticalPoint
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    {ζ : ℝ} (hf4 : HasSupercriticalPoint N f ζ) :
    minEnergy N f (ζ ^ 2) < 0 ∧ excitationThreshold N f < ENNReal.ofReal (ζ ^ 2) := by
  have hζ_sq_pos : 0 < ζ ^ 2 := sq_pos_of_pos hf4.1
  have hle : minEnergy N f (ζ ^ 2) ≤ energyFunctional N f (LatticeH1.single N 0 ζ) := by
    rw [minEnergy_def]
    exact csInf_le (bddBelow_energyFunctional_massSphere hf_cont hf1 hζ_sq_pos.le)
      ⟨LatticeH1.single N 0 ζ, single_mem_massSphere 0 ζ, rfl⟩
  have hneg : minEnergy N f (ζ ^ 2) < 0 :=
    hle.trans_lt (hf4.energyFunctional_single_lt_zero 0)
  exact ⟨hneg, (minEnergy_lt_zero_iff_excitationThreshold_lt hN hf_cont hf1 hζ_sq_pos).mp hneg⟩

/-- If $N \ge 2$ and $f \colon \mathbb{R} \to \mathbb{R}$ is continuous and satisfies
$\lim_{t \to 0} f(t)/t = 0$ and $\limsup_{t \to 0} F(t)/|t|^{2 + 4/N} < +\infty$, then the
excitation threshold is strictly positive: $0 < m^*$. -/
theorem excitationThreshold_pos_of_boundedCriticalRatio
    {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf5 : HasBoundedCriticalRatioAtZero N f) :
    0 < excitationThreshold N f := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  obtain ⟨m₀, hm₀_pos, hnonneg⟩ :=
    exists_pos_mass_minEnergy_nonneg_of_boundedCriticalRatio hN hf_cont hf1 hf5
  let m : ℝ := m₀ / 2
  have hm_pos : 0 < m := half_pos hm₀_pos
  have hm_lt : m < m₀ := half_lt_self hm₀_pos
  have hzero : minEnergy N f m = 0 :=
    le_antisymm (minEnergy_le_zero hN1 hf_cont hf1 hm_pos) (hnonneg m hm_pos hm_lt)
  have hle : ENNReal.ofReal m ≤ excitationThreshold N f :=
    (minEnergy_eq_zero_iff_le_excitationThreshold hN1 hf_cont hf1 hm_pos).mp hzero
  exact (ENNReal.ofReal_pos.mpr hm_pos).trans_le hle

private lemma exists_gt_and_ofReal_le_excitationThreshold {N : ℕ} {f : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hlt : ENNReal.ofReal m < excitationThreshold N f) :
    ∃ m₁ : ℝ, m < m₁ ∧ ENNReal.ofReal m₁ ≤ excitationThreshold N f := by
  rcases eq_or_ne (excitationThreshold N f) ⊤ with htop | hfin
  · exact ⟨m + 1, by linarith, htop ▸ le_top⟩
  · let m₁ : ℝ := (excitationThreshold N f).toReal
    have hm₁_pos : 0 < m₁ :=
      ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hm).trans hlt).ne' hfin
    have hofReal : ENNReal.ofReal m₁ = excitationThreshold N f := ENNReal.ofReal_toReal hfin
    have hmm₁ : m < m₁ :=
      (ENNReal.ofReal_lt_ofReal_iff hm₁_pos).mp (hofReal.symm ▸ hlt)
    exact ⟨m₁, hmm₁, hofReal.le⟩

/-- Under radial strict monotonicity `IsRayStrictlyIncreasing f`, for $N \ge 1$, continuous $f$
satisfying $\lim_{t \to 0} f(t)/t = 0$, and any mass $0 < m < m^*$, the infimum $E_m$ is not
achieved on $S_m$. -/
theorem not_exists_minimizer_below_excitationThreshold_of_ray
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf6 : IsRayStrictlyIncreasing f) {m : ℝ} (hm : 0 < m)
    (hlt : ENNReal.ofReal m < excitationThreshold N f) :
    ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m := by
  obtain ⟨m₁, hmm₁, hm₁_le⟩ := exists_gt_and_ofReal_le_excitationThreshold hm hlt
  have hEm : minEnergy N f m = 0 :=
    minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1 hm hlt.le
  have hEm₁ : 0 ≤ minEnergy N f m₁ :=
    (minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1 (hm.trans hmm₁) hm₁_le).ge
  exact not_exists_minimizer_of_rayStrictlyIncreasing hf_cont hf1 hf6 hm hmm₁ hEm hEm₁

/-- Under literal union strict monotonicity `IsUnionStrictlyIncreasing f`, for $N \ge 1$,
continuous $f$ satisfying $\lim_{t \to 0} f(t)/t = 0$, and any mass $0 < m < m^*$, the infimum
$E_m$ is not achieved on $S_m$. -/
theorem not_exists_minimizer_below_excitationThreshold_of_union
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf6 : IsUnionStrictlyIncreasing f) {m : ℝ} (hm : 0 < m)
    (hlt : ENNReal.ofReal m < excitationThreshold N f) :
    ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m := by
  obtain ⟨m₁, hmm₁, hm₁_le⟩ := exists_gt_and_ofReal_le_excitationThreshold hm hlt
  have hEm : minEnergy N f m = 0 :=
    minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1 hm hlt.le
  have hnonneg : ∀ μ : ℝ, 0 < μ → μ ≤ m₁ → 0 ≤ minEnergy N f μ := fun μ hμ hμm₁ ↦
    (minEnergy_eq_zero_of_le_excitationThreshold hN hf_cont hf1 hμ
      ((ENNReal.ofReal_le_ofReal hμm₁).trans hm₁_le)).ge
  exact not_exists_minimizer_of_unionStrictlyIncreasing hN hf_cont hf1 hf6 hm hmm₁ hnonneg hEm

end ThresholdBoundsAndNonAchievement

/-! ### 2. Main Excitation-Threshold Dichotomy and Subcritical Existence Theorems -/

section MainDichotomyAndSubcritical

/-- **Excitation-threshold dichotomy under radial monotonicity**: for $N \ge 2$ and continuous
$f \colon \mathbb{R} \to \mathbb{R}$ satisfying $\lim_{t \to 0} f(t)/t = 0$:
1. $I$ is bounded from below on $S_m$ for every $m > 0$;
2. $m \mapsto E_m$ is non-increasing on $(0, +\infty)$;
3. $m \mapsto E_m$ is continuous on $(0, +\infty)$;
4. there exists a unique threshold $m^* \in [0, +\infty]$ (`excitationThreshold N f`) such that
   $E_m = 0$ for $0 < m \le m^*$ and $E_m < 0$ for $m > m^*$;
5. under `IsRayNonDecreasing f` and `IsPotentialAbsMajorized f`, for every $m > m^*$ ($m > 0$),
   $E_m$ is achieved by a strictly positive Schwarz-symmetric normalized solution $(u, \lambda)$;
6. if `HasSupercriticalPoint N f ζ` holds, then $m^* < \zeta^2$;
7. if `HasBoundedCriticalRatioAtZero N f` holds, then $0 < m^*$;
8. under `IsRayStrictlyIncreasing f`, for every $0 < m < m^*$, $E_m$ is not achieved on $S_m$. -/
theorem minEnergy_threshold_dichotomy_of_ray
    {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    (∀ m : ℝ, 0 < m → BddBelow (energyFunctional N f '' massSphere N m)) ∧
    AntitoneOn (minEnergy N f) (Set.Ioi 0) ∧
    ContinuousOn (minEnergy N f) (Set.Ioi 0) ∧
    (∃! mStar : ℝ≥0∞, ∀ m : ℝ, 0 < m →
      (ENNReal.ofReal m ≤ mStar → minEnergy N f m = 0) ∧
      (mStar < ENNReal.ofReal m → minEnergy N f m < 0)) ∧
    (IsRayNonDecreasing f → IsPotentialAbsMajorized f →
      ∀ m : ℝ, 0 < m → excitationThreshold N f < ENNReal.ofReal m →
        ∃ u ∈ massSphere N m,
          energyFunctional N f u = minEnergy N f m ∧
          ⇑u ∈ schwarzSymmetricSet N ∧
          (∀ x : Fin N → ℤ, 0 < u x) ∧
          ∃ lam : ℝ, IsNormalizedSolution N f m u lam) ∧
    (∀ ζ : ℝ, HasSupercriticalPoint N f ζ →
      excitationThreshold N f < ENNReal.ofReal (ζ ^ 2)) ∧
    (HasBoundedCriticalRatioAtZero N f → 0 < excitationThreshold N f) ∧
    (IsRayStrictlyIncreasing f →
      ∀ m : ℝ, 0 < m → ENNReal.ofReal m < excitationThreshold N f →
        ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  refine ⟨fun _ hm ↦ bddBelow_energyFunctional_massSphere hf_cont hf1 hm.le,
    antitoneOn_minEnergy hN1 hf_cont hf1,
    continuousOn_minEnergy hf_cont hf1,
    existsUnique_excitationThreshold hN1 hf_cont hf1,
    fun hf2 hf3 _ hm hlt ↦ exists_pos_schwarzSymmetric_minimizer_of_ray hf_cont hf1 hf2 hf3 hm
      (minEnergy_lt_zero_of_excitationThreshold_lt hN1 hf_cont hf1 hm hlt),
    fun _ hf4 ↦
      (minEnergy_sq_lt_zero_and_excitationThreshold_lt_of_supercriticalPoint hN1 hf_cont hf1 hf4).2,
    excitationThreshold_pos_of_boundedCriticalRatio hN hf_cont hf1,
    fun hf6 _ hm hlt ↦
      not_exists_minimizer_below_excitationThreshold_of_ray hN1 hf_cont hf1 hf6 hm hlt⟩

/-- **Excitation-threshold dichotomy under literal union monotonicity**: for $N \ge 2$ and
continuous $f \colon \mathbb{R} \to \mathbb{R}$ satisfying $\lim_{t \to 0} f(t)/t = 0$, the full
eight-part energy-curve and threshold dichotomy holds with `IsUnionNonDecreasing` and
`IsUnionStrictlyIncreasing` in place of their radial counterparts. -/
theorem minEnergy_threshold_dichotomy_of_union
    {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    (∀ m : ℝ, 0 < m → BddBelow (energyFunctional N f '' massSphere N m)) ∧
    AntitoneOn (minEnergy N f) (Set.Ioi 0) ∧
    ContinuousOn (minEnergy N f) (Set.Ioi 0) ∧
    (∃! mStar : ℝ≥0∞, ∀ m : ℝ, 0 < m →
      (ENNReal.ofReal m ≤ mStar → minEnergy N f m = 0) ∧
      (mStar < ENNReal.ofReal m → minEnergy N f m < 0)) ∧
    (IsUnionNonDecreasing f → IsPotentialAbsMajorized f →
      ∀ m : ℝ, 0 < m → excitationThreshold N f < ENNReal.ofReal m →
        ∃ u ∈ massSphere N m,
          energyFunctional N f u = minEnergy N f m ∧
          ⇑u ∈ schwarzSymmetricSet N ∧
          (∀ x : Fin N → ℤ, 0 < u x) ∧
          ∃ lam : ℝ, IsNormalizedSolution N f m u lam) ∧
    (∀ ζ : ℝ, HasSupercriticalPoint N f ζ →
      excitationThreshold N f < ENNReal.ofReal (ζ ^ 2)) ∧
    (HasBoundedCriticalRatioAtZero N f → 0 < excitationThreshold N f) ∧
    (IsUnionStrictlyIncreasing f →
      ∀ m : ℝ, 0 < m → ENNReal.ofReal m < excitationThreshold N f →
        ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  refine ⟨fun _ hm ↦ bddBelow_energyFunctional_massSphere hf_cont hf1 hm.le,
    antitoneOn_minEnergy hN1 hf_cont hf1,
    continuousOn_minEnergy hf_cont hf1,
    existsUnique_excitationThreshold hN1 hf_cont hf1,
    fun hf2 hf3 _ hm hlt ↦ exists_pos_schwarzSymmetric_minimizer_of_union hf_cont hf1 hf2 hf3 hm
      (minEnergy_lt_zero_of_excitationThreshold_lt hN1 hf_cont hf1 hm hlt),
    fun _ hf4 ↦
      (minEnergy_sq_lt_zero_and_excitationThreshold_lt_of_supercriticalPoint hN1 hf_cont hf1 hf4).2,
    excitationThreshold_pos_of_boundedCriticalRatio hN hf_cont hf1,
    fun hf6 _ hm hlt ↦
      not_exists_minimizer_below_excitationThreshold_of_union hN1 hf_cont hf1 hf6 hm hlt⟩

private lemma exists_threshold_lt_sq_of_monotoneOn_Ioi
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf2_pos : MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0))
    (hf3 : IsPotentialAbsMajorized f) {ζ : ℝ} (hf4 : HasSupercriticalPoint N f ζ) :
    ∃ mStar : ℝ, 0 ≤ mStar ∧ mStar < ζ ^ 2 ∧
      ENNReal.ofReal mStar = excitationThreshold N f ∧
      ∀ m : ℝ, mStar < m →
        ∃ u ∈ massSphere N m,
          energyFunctional N f u = minEnergy N f m ∧
          ⇑u ∈ schwarzSymmetricSet N ∧
          (∀ x : Fin N → ℤ, 0 < u x) ∧
          ∃ lam : ℝ, IsNormalizedSolution N f m u lam := by
  have hlt :=
    (minEnergy_sq_lt_zero_and_excitationThreshold_lt_of_supercriticalPoint hN hf_cont hf1 hf4).2
  have hfin : excitationThreshold N f ≠ ⊤ := ne_top_of_lt hlt
  let mStar : ℝ := (excitationThreshold N f).toReal
  have hmStar_nn : 0 ≤ mStar := ENNReal.toReal_nonneg
  have hofReal : ENNReal.ofReal mStar = excitationThreshold N f := ENNReal.ofReal_toReal hfin
  have hmStar_lt : mStar < ζ ^ 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hf4.1)).mp (hofReal.symm ▸ hlt)
  refine ⟨mStar, hmStar_nn, hmStar_lt, hofReal, fun m hm_gt ↦ ?_⟩
  have hm_pos : 0 < m := hmStar_nn.trans_lt hm_gt
  have hth_lt : excitationThreshold N f < ENNReal.ofReal m :=
    hofReal ▸ (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr hm_gt
  exact exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi hf_cont hf1 hf2_pos hf3 hm_pos
    (minEnergy_lt_zero_of_excitationThreshold_lt hN hf_cont hf1 hm_pos hth_lt)

/-- If $N \ge 1$ and $f$ is continuous and satisfies `IsZeroTangent`, `IsRayNonDecreasing`,
`IsPotentialAbsMajorized`, and `HasSupercriticalPoint N f ζ`, then there exists a finite threshold
$m^* \in [0, \zeta^2)$ representing `excitationThreshold N f` such that for every $m > m^*$, $E_m$
is achieved by a strictly positive Schwarz-symmetric normalized solution $(u, \lambda)$ of
$-\Delta u = f(u) + \lambda u$. -/
theorem exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_ray
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf2 : IsRayNonDecreasing f) (hf3 : IsPotentialAbsMajorized f)
    {ζ : ℝ} (hf4 : HasSupercriticalPoint N f ζ) :
    ∃ mStar : ℝ, 0 ≤ mStar ∧ mStar < ζ ^ 2 ∧
      ENNReal.ofReal mStar = excitationThreshold N f ∧
      ∀ m : ℝ, mStar < m →
        ∃ u ∈ massSphere N m,
          energyFunctional N f u = minEnergy N f m ∧
          ⇑u ∈ schwarzSymmetricSet N ∧
          (∀ x : Fin N → ℤ, 0 < u x) ∧
          ∃ lam : ℝ, IsNormalizedSolution N f m u lam :=
  exists_threshold_lt_sq_of_monotoneOn_Ioi hN hf_cont hf1 hf2.monotoneOn_Ioi hf3 hf4

/-- If $N \ge 1$ and $f$ is continuous and satisfies `IsZeroTangent`, `IsUnionNonDecreasing`,
`IsPotentialAbsMajorized`, and `HasSupercriticalPoint N f ζ`, then there exists a finite threshold
$m^* \in [0, \zeta^2)$ representing `excitationThreshold N f` such that for every $m > m^*$, $E_m$
is achieved by a strictly positive Schwarz-symmetric normalized solution $(u, \lambda)$ of
$-\Delta u = f(u) + \lambda u$. -/
theorem exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_union
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf2 : IsUnionNonDecreasing f) (hf3 : IsPotentialAbsMajorized f)
    {ζ : ℝ} (hf4 : HasSupercriticalPoint N f ζ) :
    ∃ mStar : ℝ, 0 ≤ mStar ∧ mStar < ζ ^ 2 ∧
      ENNReal.ofReal mStar = excitationThreshold N f ∧
      ∀ m : ℝ, mStar < m →
        ∃ u ∈ massSphere N m,
          energyFunctional N f u = minEnergy N f m ∧
          ⇑u ∈ schwarzSymmetricSet N ∧
          (∀ x : Fin N → ℤ, 0 < u x) ∧
          ∃ lam : ℝ, IsNormalizedSolution N f m u lam :=
  exists_threshold_lt_sq_of_monotoneOn_Ioi hN hf_cont hf1 hf2.monotoneOn_Ioi hf3 hf4

/-- **$L^2$-subcritical strict monotonicity and minimizer existence without monotonicity of
$F(t)/t^2$**: for $N \ge 1$ and continuous $f \colon \mathbb{R} \to \mathbb{R}$ satisfying
`IsZeroTangent f` and `HasInfiniteCriticalRatioAtZero N f`, we have $-\infty < E_m < 0$ for all
$m > 0$, $m \mapsto E_m$ is strictly decreasing and continuous on $(0, +\infty)$, and if
`IsPotentialAbsMajorized f` holds then for every $m > 0$ the infimum $E_m$ is achieved by a
strictly positive Schwarz-symmetric normalized solution $(u, \lambda)$ of
$-\Delta u = f(u) + \lambda u$. -/
theorem subcritical_minEnergy_strictAntiOn_and_minimizer
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf7 : HasInfiniteCriticalRatioAtZero N f) :
    (∀ m : ℝ, 0 < m →
      BddBelow (energyFunctional N f '' massSphere N m) ∧ minEnergy N f m < 0) ∧
    StrictAntiOn (minEnergy N f) (Set.Ioi 0) ∧
    ContinuousOn (minEnergy N f) (Set.Ioi 0) ∧
    (IsPotentialAbsMajorized f → ∀ m : ℝ, 0 < m →
      ∃ u ∈ massSphere N m,
        energyFunctional N f u = minEnergy N f m ∧
        ⇑u ∈ schwarzSymmetricSet N ∧
        (∀ x : Fin N → ℤ, 0 < u x) ∧
        ∃ lam : ℝ, IsNormalizedSolution N f m u lam) := by
  have hneg : ∀ m : ℝ, 0 < m → minEnergy N f m < 0 :=
    fun _ hm ↦ minEnergy_lt_zero_of_infiniteCriticalRatio hN hf_cont hf1 hf7 hm
  have hstrict : StrictAntiOn (minEnergy N f) (Set.Ioi 0) :=
    strictAntiOn_minEnergy_of_forall_lt_zero hN hf_cont hf1 hneg
  refine ⟨fun m hm ↦ ⟨bddBelow_energyFunctional_massSphere hf_cont hf1 hm.le, hneg m hm⟩,
    hstrict,
    continuousOn_minEnergy hf_cont hf1,
    fun hf3 m hm ↦ exists_pos_schwarzSymmetric_minimizer_of_strictAntiOn
      hf_cont hf1 hf3 hstrict hm (hneg m hm)⟩

end MainDichotomyAndSubcritical

/-! ### 3. General $L^2$-Criticality Regime Threshold Classification -/

section CriticalityRegimes

/-- Every $L^2$-subcritical nonlinearity ($N \ge 1$) has zero excitation threshold: $m^* = 0$. -/
theorem excitationThreshold_eq_zero_of_subcritical
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf : IsL2SubcriticalNonlinearity N f) :
    excitationThreshold N f = 0 :=
  (excitationThreshold_eq_zero_iff hN hf_cont hf1).mpr fun _ hm ↦
    minEnergy_lt_zero_of_infiniteCriticalRatio hN hf_cont hf1
      (isL2SubcriticalNonlinearity_iff.mp hf) hm

/-- Under `ExistsSupercriticalPoint N f` ($N \ge 1$), the excitation threshold is finite:
$m^* < +\infty$. -/
theorem excitationThreshold_lt_top_of_existsSupercriticalPoint
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf4 : ExistsSupercriticalPoint N f) :
    excitationThreshold N f < ⊤ := by
  obtain ⟨ζ, hζ⟩ := existsSupercriticalPoint_iff.mp hf4
  exact (minEnergy_sq_lt_zero_and_excitationThreshold_lt_of_supercriticalPoint
    hN hf_cont hf1 hζ).2.trans ENNReal.ofReal_lt_top

/-- Every $L^2$-critical nonlinearity on $\mathbb{Z}^N$ ($N \ge 2$) has strictly positive
excitation threshold: $0 < m^*$. -/
theorem excitationThreshold_pos_of_critical
    {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf : IsL2CriticalNonlinearity N f) :
    0 < excitationThreshold N f :=
  excitationThreshold_pos_of_boundedCriticalRatio hN hf_cont hf1
    (isL2CriticalNonlinearity_iff.mp hf).1

/-- Every $L^2$-critical nonlinearity on $\mathbb{Z}^N$ ($N \ge 2$) satisfying
`ExistsSupercriticalPoint N f` has finite positive excitation threshold $0 < m^* < +\infty$. -/
theorem excitationThreshold_pos_and_lt_top_of_critical
    {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf : IsL2CriticalNonlinearity N f) (hf4 : ExistsSupercriticalPoint N f) :
    0 < excitationThreshold N f ∧ excitationThreshold N f < ⊤ :=
  ⟨excitationThreshold_pos_of_critical hN hf_cont hf1 hf,
    excitationThreshold_lt_top_of_existsSupercriticalPoint (Nat.one_le_of_lt hN) hf_cont hf1 hf4⟩

/-- Every $L^2$-supercritical nonlinearity on $\mathbb{Z}^N$ ($N \ge 2$) has strictly positive
excitation threshold: $0 < m^*$. -/
theorem excitationThreshold_pos_of_supercritical
    {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf : IsL2SupercriticalNonlinearity N f) :
    0 < excitationThreshold N f :=
  excitationThreshold_pos_of_boundedCriticalRatio hN hf_cont hf1 hf.hasBoundedCriticalRatioAtZero

/-- Every $L^2$-supercritical nonlinearity on $\mathbb{Z}^N$ ($N \ge 2$) satisfying
`ExistsSupercriticalPoint N f` has finite positive excitation threshold $0 < m^* < +\infty$. -/
theorem excitationThreshold_pos_and_lt_top_of_supercritical
    {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf : IsL2SupercriticalNonlinearity N f) (hf4 : ExistsSupercriticalPoint N f) :
    0 < excitationThreshold N f ∧ excitationThreshold N f < ⊤ :=
  ⟨excitationThreshold_pos_of_supercritical hN hf_cont hf1 hf,
    excitationThreshold_lt_top_of_existsSupercriticalPoint (Nat.one_le_of_lt hN) hf_cont hf1 hf4⟩

end CriticalityRegimes

/-! ### 4. Weinstein's Power-Nonlinearity Threshold Formula -/

section WeinsteinFormula

private lemma summable_abs_rpow_of_gt_two {N : ℕ} {p : ℝ} (hp : 2 < p) (u : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ |u x| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hmem : Memℓp (⇑u) (ENNReal.ofReal p) := u.memℓp.of_exponent_ge hle
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hpos_toReal : 0 < (ENNReal.ofReal p).toReal := by
    rw [htoReal]
    exact hp_pos
  simpa only [htoReal, Real.norm_eq_abs] using hmem.summable hpos_toReal

private lemma tsum_abs_rpow_pos_of_ne_zero {N : ℕ} {p : ℝ} (hp : 2 < p) {u : LatticeH1 N}
    (hu : u ≠ 0) :
    0 < ∑' x : Fin N → ℤ, |u x| ^ p := by
  have hex : ∃ x₀ : Fin N → ℤ, u x₀ ≠ 0 := by
    by_contra! h
    exact hu (LatticeH1.ext h)
  obtain ⟨x₀, hx₀⟩ := hex
  calc
    0 < |u x₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p
    _ = ∑ x ∈ ({x₀} : Finset (Fin N → ℤ)), |u x| ^ p := by simp
    _ ≤ ∑' x : Fin N → ℤ, |u x| ^ p :=
        (summable_abs_rpow_of_gt_two hp u).sum_le_tsum {x₀}
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

private lemma weinsteinRayleigh_smul {N : ℕ} {p : ℝ} {c : ℝ} (hc : 0 < c) (u : LatticeH1 N) :
    ‖latticeH1EquivLp2 N (c • u)‖ ^ (p - 2) * dirichletEnergy (c • u) /
        (∑' x : Fin N → ℤ, |(c • u) x| ^ p) =
      ‖latticeH1EquivLp2 N u‖ ^ (p - 2) * dirichletEnergy u /
        ∑' x : Fin N → ℤ, |u x| ^ p := by
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hnorm : ‖latticeH1EquivLp2 N (c • u)‖ ^ (p - 2) =
      c ^ (p - 2) * ‖latticeH1EquivLp2 N u‖ ^ (p - 2) := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      Real.mul_rpow hc.le (norm_nonneg _)]
  have hdir : dirichletEnergy ⇑(c • u) = c ^ 2 * dirichletEnergy ⇑u := by
    rw [LatticeH1.coe_smul, dirichletEnergy_smul]
  have hcp_eq : c ^ (p - 2) * c ^ 2 = c ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_add hc]
    congr 1
    ring
  have hnum : ‖latticeH1EquivLp2 N (c • u)‖ ^ (p - 2) * dirichletEnergy (c • u) =
      c ^ p * (‖latticeH1EquivLp2 N u‖ ^ (p - 2) * dirichletEnergy u) := by
    rw [hnorm, hdir, ← hcp_eq]
    ring
  have hden : (∑' x : Fin N → ℤ, |(c • u) x| ^ p) = c ^ p * ∑' x : Fin N → ℤ, |u x| ^ p := by
    rw [← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [LatticeH1.smul_apply, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [hnum, hden, mul_div_mul_left _ _ hcp_pos.ne']

private lemma energyFunctional_powerNonlinearity_lt_zero_iff
    {N : ℕ} {p m : ℝ} (hp : 2 < p) (hm : 0 < m) {u : LatticeH1 N} (hu : u ∈ massSphere N m) :
    energyFunctional N (powerNonlinearity p) u < 0 ↔
      ‖latticeH1EquivLp2 N u‖ ^ (p - 2) * dirichletEnergy u /
          (∑' x : Fin N → ℤ, |u x| ^ p) <
        (2 / p) * m ^ ((p - 2) / 2) := by
  have hp_pos : 0 < p := by linarith
  have hu_ne : u ≠ 0 := ne_zero_of_mem_massSphere hm hu
  have hS_pos : 0 < ∑' x : Fin N → ℤ, |u x| ^ p := tsum_abs_rpow_pos_of_ne_zero hp hu_ne
  have hnorm_p2 : ‖latticeH1EquivLp2 N u‖ ^ (p - 2) = m ^ ((p - 2) / 2) := by
    rw [norm_lp2_eq_sqrt_of_mem_massSphere hu, Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le]
    congr 1
    ring
  have hm_rpow_pos : 0 < m ^ ((p - 2) / 2) := Real.rpow_pos_of_pos hm _
  have hI_eq : energyFunctional N (powerNonlinearity p) u =
      (1 / 2 : ℝ) * dirichletEnergy u - (1 / p) * ∑' x : Fin N → ℤ, |u x| ^ p := by
    rw [energyFunctional_def]
    simp_rw [potential_powerNonlinearity hp, div_eq_inv_mul]
    rw [tsum_mul_left]
    ring
  have h2p : (2 / p : ℝ) = 2 * (1 / p) := by ring
  rw [hI_eq, hnorm_p2, div_lt_iff₀ hS_pos]
  constructor
  · intro hlt
    have hdir_lt : dirichletEnergy u < (2 / p) * ∑' x : Fin N → ℤ, |u x| ^ p := by
      rw [h2p]; linarith
    calc
      m ^ ((p - 2) / 2) * dirichletEnergy u
          < m ^ ((p - 2) / 2) * ((2 / p) * ∑' x : Fin N → ℤ, |u x| ^ p) :=
        mul_lt_mul_of_pos_left hdir_lt hm_rpow_pos
      _ = (2 / p) * m ^ ((p - 2) / 2) * ∑' x : Fin N → ℤ, |u x| ^ p := by ring
  · intro hlt
    have hmul : m ^ ((p - 2) / 2) * dirichletEnergy u <
        m ^ ((p - 2) / 2) * ((2 / p) * ∑' x : Fin N → ℤ, |u x| ^ p) := by
      linarith
    have hdir_lt : dirichletEnergy u < (2 / p) * ∑' x : Fin N → ℤ, |u x| ^ p :=
      lt_of_mul_lt_mul_left hmul hm_rpow_pos.le
    rw [h2p] at hdir_lt
    linarith

private lemma minEnergy_powerNonlinearity_lt_zero_iff
    {N : ℕ} {p m : ℝ} (hp : 2 < p) (hm : 0 < m) :
    minEnergy N (powerNonlinearity p) m < 0 ↔
      weinsteinQuotient N p < (2 / p) * m ^ ((p - 2) / 2) := by
  let q : LatticeH1 N → ℝ := fun u ↦
    ‖latticeH1EquivLp2 N u‖ ^ (p - 2) * dirichletEnergy u / ∑' x : Fin N → ℤ, |u x| ^ p
  have hne_nz : ({u : LatticeH1 N | u ≠ 0}).Nonempty :=
    ⟨LatticeH1.single N 0 1,
      ne_zero_of_mem_massSphere zero_lt_one
        (by simpa using single_mem_massSphere (N := N) (0 : Fin N → ℤ) 1)⟩
  have hbdd_q : BddBelow (q '' {u : LatticeH1 N | u ≠ 0}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact div_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (dirichletEnergy_nonneg u))
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  constructor
  · intro hmin
    rw [minEnergy_def] at hmin
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ :=
      exists_lt_of_csInf_lt ((nonempty_massSphere hm.le).image _) hmin
    have hq_lt : q u < (2 / p) * m ^ ((p - 2) / 2) :=
      (energyFunctional_powerNonlinearity_lt_zero_iff hp hm hu).mp hu_lt
    rw [weinsteinQuotient_def]
    exact (csInf_le hbdd_q ⟨u, ne_zero_of_mem_massSphere hm hu, rfl⟩).trans_lt hq_lt
  · intro hw
    rw [weinsteinQuotient_def] at hw
    obtain ⟨_, ⟨u₀, hu₀_ne, rfl⟩, hu₀_lt⟩ := exists_lt_of_csInf_lt (hne_nz.image q) hw
    let m₀ : ℝ := ‖latticeH1EquivLp2 N u₀‖ ^ 2
    have hlp_ne : latticeH1EquivLp2 N u₀ ≠ 0 :=
      (map_ne_zero_iff (latticeH1EquivLp2 N) (latticeH1EquivLp2 N).injective).mpr hu₀_ne
    have hm₀_pos : 0 < m₀ := sq_pos_of_pos (norm_pos_iff.mpr hlp_ne)
    let c : ℝ := Real.sqrt (m / m₀)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hm hm₀_pos)
    have hc_sphere : c • u₀ ∈ massSphere N m :=
      smul_mem_massSphere hm₀_pos hm.le (mem_massSphere_iff.mpr rfl)
    have hq_smul : q (c • u₀) < (2 / p) * m ^ ((p - 2) / 2) := by
      dsimp only [q]
      rw [weinsteinRayleigh_smul hc_pos u₀]
      exact hu₀_lt
    have hI_lt : energyFunctional N (powerNonlinearity p) (c • u₀) < 0 :=
      (energyFunctional_powerNonlinearity_lt_zero_iff hp hm hc_sphere).mpr hq_smul
    rw [minEnergy_def]
    exact (csInf_le
      (bddBelow_energyFunctional_massSphere (continuous_powerNonlinearity hp)
        (isZeroTangent_powerNonlinearity hp) hm.le)
      ⟨c • u₀, hc_sphere, rfl⟩).trans_lt hI_lt

/-- **Weinstein's excitation-threshold formula**: for $N \ge 1$ and $p > 2$, the excitation
threshold of the pure-power nonlinearity $f(t) = |t|^{p - 2} t$ equals
$(\frac{p}{2} J^{p, N})^{2 / (p - 2)}$, where $J^{p, N}$ is `weinsteinQuotient N p`. -/
theorem excitationThreshold_powerNonlinearity
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) :
    excitationThreshold N (powerNonlinearity p) =
      ENNReal.ofReal ((p / 2 * weinsteinQuotient N p) ^ (2 / (p - 2))) := by
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp
  have hexp_pos : 0 < 2 / (p - 2) := div_pos two_pos hp2_pos
  have hf_cont := continuous_powerNonlinearity hp
  have hf1 := isZeroTangent_powerNonlinearity hp
  let J : ℝ := weinsteinQuotient N p
  have hJ_nn : 0 ≤ J := weinsteinQuotient_nonneg N p
  let m₀ : ℝ := (p / 2 * J) ^ (2 / (p - 2))
  have hpJ_nn : 0 ≤ p / 2 * J := mul_nonneg (by positivity) hJ_nn
  have hiff : ∀ m : ℝ, 0 < m →
      (minEnergy N (powerNonlinearity p) m < 0 ↔
        ENNReal.ofReal m₀ < ENNReal.ofReal m) := fun m hm ↦ by
    have hm_rpow_nn : 0 ≤ m ^ ((p - 2) / 2) := Real.rpow_nonneg hm.le _
    have hm_inv : (m ^ ((p - 2) / 2)) ^ (2 / (p - 2)) = m := by
      rw [← Real.rpow_mul hm.le]
      have hexp1 : (p - 2) / 2 * (2 / (p - 2)) = 1 := by field_simp [hp2_pos.ne']
      rw [hexp1, Real.rpow_one]
    have halg : J < (2 / p) * m ^ ((p - 2) / 2) ↔ p / 2 * J < m ^ ((p - 2) / 2) := by
      constructor
      · intro h
        calc
          p / 2 * J < p / 2 * ((2 / p) * m ^ ((p - 2) / 2)) :=
            mul_lt_mul_of_pos_left h (by positivity)
          _ = m ^ ((p - 2) / 2) := by field_simp [hp_pos.ne']
      · intro h
        calc
          J = (2 / p) * (p / 2 * J) := by field_simp [hp_pos.ne']
          _ < (2 / p) * m ^ ((p - 2) / 2) := mul_lt_mul_of_pos_left h (by positivity)
    rw [minEnergy_powerNonlinearity_lt_zero_iff hp hm, halg,
      ← Real.rpow_lt_rpow_iff hpJ_nn hm_rpow_nn hexp_pos, hm_inv,
      ENNReal.ofReal_lt_ofReal_iff hm]
  refine (eq_excitationThreshold_of_forall hN hf_cont hf1 ?_).symm
  intro m hm
  refine ⟨fun hle ↦ ?_, (hiff m hm).mpr⟩
  have hnot_lt : ¬ minEnergy N (powerNonlinearity p) m < 0 :=
    fun hneg ↦ not_lt_of_ge hle ((hiff m hm).mp hneg)
  exact le_antisymm (minEnergy_le_zero hN hf_cont hf1 hm) (not_lt.mp hnot_lt)

/-- Strict positivity $0 < J^{p, N}$ of Weinstein's quotient for $N \ge 2$ and
$p \ge 2 + 4 / N$. -/
theorem weinsteinQuotient_pos
    {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 2 + (4 : ℝ) / (N : ℝ) ≤ p) :
    0 < weinsteinQuotient N p := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h4 : 0 < (4 : ℝ) / (N : ℝ) := by positivity
  have hp2 : 2 < p := by linarith
  have hf5 : HasBoundedCriticalRatioAtZero N (powerNonlinearity p) := by
    rcases hp.eq_or_lt with rfl | hgt
    · exact (isL2CriticalNonlinearity_powerNonlinearity hN1).1
    · exact (isL2SupercriticalNonlinearity_powerNonlinearity hN1 hgt).hasBoundedCriticalRatioAtZero
  have hpos : 0 < excitationThreshold N (powerNonlinearity p) :=
    excitationThreshold_pos_of_boundedCriticalRatio hN
      (continuous_powerNonlinearity hp2) (isZeroTangent_powerNonlinearity hp2) hf5
  rw [excitationThreshold_powerNonlinearity hN1 hp2, ENNReal.ofReal_pos] at hpos
  refine lt_of_le_of_ne (weinsteinQuotient_nonneg N p) fun h0 ↦ ?_
  have hexp_ne : (2 / (p - 2) : ℝ) ≠ 0 := (div_pos two_pos (sub_pos.mpr hp2)).ne'
  rw [← h0, mul_zero, Real.zero_rpow hexp_ne] at hpos
  exact lt_irrefl 0 hpos

end WeinsteinFormula

/-! ### 5. Concrete Non-Degenerate Instantiations on $\mathbb{Z}^N$ ($N \ge 2$) -/

section ConcreteInstantiations

private lemma dichotomy_at_toReal
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf2_pos : MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0))
    (hf3 : IsPotentialAbsMajorized f)
    (hpos : 0 < excitationThreshold N f) (hlt_top : excitationThreshold N f < ⊤)
    (hnonach : ∀ m : ℝ, 0 < m → ENNReal.ofReal m < excitationThreshold N f →
      ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m) :
    (∀ m : ℝ, 0 < m → m < (excitationThreshold N f).toReal →
      ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m) ∧
    (∀ m : ℝ, (excitationThreshold N f).toReal < m →
      ∃ u ∈ massSphere N m,
        energyFunctional N f u = minEnergy N f m ∧
        ⇑u ∈ schwarzSymmetricSet N ∧
        (∀ x : Fin N → ℤ, 0 < u x) ∧
        ∃ lam : ℝ, IsNormalizedSolution N f m u lam) := by
  have hfin : excitationThreshold N f ≠ ⊤ := hlt_top.ne
  have htoReal_pos : 0 < (excitationThreshold N f).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have hofReal : ENNReal.ofReal (excitationThreshold N f).toReal = excitationThreshold N f :=
    ENNReal.ofReal_toReal hfin
  refine ⟨fun m hm hm_lt ↦ hnonach m hm ?_, fun m hm_gt ↦ ?_⟩
  · rw [← hofReal]
    exact (ENNReal.ofReal_lt_ofReal_iff htoReal_pos).mpr hm_lt
  · have hm_pos : 0 < m := htoReal_pos.trans hm_gt
    have hth_lt : excitationThreshold N f < ENNReal.ofReal m := by
      rw [← hofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr hm_gt
    exact exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi hf_cont hf1 hf2_pos hf3 hm_pos
      (minEnergy_lt_zero_of_excitationThreshold_lt hN hf_cont hf1 hm_pos hth_lt)

/-- **Critical and supercritical pure-power dichotomy on $\mathbb{Z}^N$ ($N \ge 2$)**: for
$s \ge 2 + 4 / N$, the pure-power nonlinearity $f(t) = |t|^{s - 2} t$ has a finite positive
excitation threshold $0 < m^* < +\infty$, admits no constrained minimizer on $S_m$ for
$0 < m < m^*$, and admits a strictly positive Schwarz-symmetric normalized solution $(u, \lambda)$
achieving $E_m$ for every $m > m^*$. -/
theorem powerNonlinearity_critical_supercritical_dichotomy
    {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 2 + 4 / (N : ℝ) ≤ s) :
    0 < excitationThreshold N (powerNonlinearity s) ∧
    excitationThreshold N (powerNonlinearity s) < ⊤ ∧
    (∀ m : ℝ, 0 < m → m < (excitationThreshold N (powerNonlinearity s)).toReal →
      ¬ ∃ u ∈ massSphere N m,
        energyFunctional N (powerNonlinearity s) u =
          minEnergy N (powerNonlinearity s) m) ∧
    (∀ m : ℝ, (excitationThreshold N (powerNonlinearity s)).toReal < m →
      ∃ u ∈ massSphere N m,
        energyFunctional N (powerNonlinearity s) u =
          minEnergy N (powerNonlinearity s) m ∧
        ⇑u ∈ schwarzSymmetricSet N ∧
        (∀ x : Fin N → ℤ, 0 < u x) ∧
        ∃ lam : ℝ, IsNormalizedSolution N (powerNonlinearity s) m u lam) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h4 : 0 < 4 / (N : ℝ) := by positivity
  have hs2 : 2 < s := by linarith
  have hf_cont := continuous_powerNonlinearity hs2
  have hf1 := isZeroTangent_powerNonlinearity hs2
  have hf5 : HasBoundedCriticalRatioAtZero N (powerNonlinearity s) := by
    rcases hs.eq_or_lt with rfl | hgt
    · exact (isL2CriticalNonlinearity_powerNonlinearity hN1).1
    · exact (isL2SupercriticalNonlinearity_powerNonlinearity hN1 hgt).hasBoundedCriticalRatioAtZero
  have hpos := excitationThreshold_pos_of_boundedCriticalRatio hN hf_cont hf1 hf5
  have hlt_top := excitationThreshold_lt_top_of_existsSupercriticalPoint hN1 hf_cont hf1
    (existsSupercriticalPoint_powerNonlinearity N hs2)
  obtain ⟨hnonach, hach⟩ := dichotomy_at_toReal hN1 hf_cont hf1
    (isRayNonDecreasing_powerNonlinearity hs2).monotoneOn_Ioi
    (isPotentialAbsMajorized_powerNonlinearity s) hpos hlt_top
    (fun _ hm hlt ↦ not_exists_minimizer_below_excitationThreshold_of_ray hN1 hf_cont hf1
      (isRayStrictlyIncreasing_powerNonlinearity hs2) hm hlt)
  exact ⟨hpos, hlt_top, hnonach, hach⟩

/-- **Subcritical pure-power existence on $\mathbb{Z}^N$ ($N \ge 2$)**: for
$2 < s < 2 + 4 / N$, the pure-power nonlinearity $f(t) = |t|^{s - 2} t$ has zero excitation
threshold $m^* = 0$, strictly decreasing ground-state energy curve $m \mapsto E_m$ on
$(0, +\infty)$, and a strictly positive Schwarz-symmetric normalized solution $(u, \lambda)$
achieving $E_m$ for every $m > 0$. -/
theorem powerNonlinearity_subcritical_minimizer
    {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs2 : 2 < s) (hsN : s < 2 + 4 / (N : ℝ)) :
    excitationThreshold N (powerNonlinearity s) = 0 ∧
    StrictAntiOn (minEnergy N (powerNonlinearity s)) (Set.Ioi 0) ∧
    ∀ m : ℝ, 0 < m →
      ∃ u ∈ massSphere N m,
        energyFunctional N (powerNonlinearity s) u =
          minEnergy N (powerNonlinearity s) m ∧
        ⇑u ∈ schwarzSymmetricSet N ∧
        (∀ x : Fin N → ℤ, 0 < u x) ∧
        ∃ lam : ℝ, IsNormalizedSolution N (powerNonlinearity s) m u lam := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hf_cont := continuous_powerNonlinearity hs2
  have hf1 := isZeroTangent_powerNonlinearity hs2
  have hsub := isL2SubcriticalNonlinearity_powerNonlinearity hN1 hs2 hsN
  obtain ⟨_, hstrict, _, hmin⟩ := subcritical_minEnergy_strictAntiOn_and_minimizer hN1 hf_cont hf1
    (isL2SubcriticalNonlinearity_iff.mp hsub)
  exact ⟨excitationThreshold_eq_zero_of_subcritical hN1 hf_cont hf1 hsub,
    hstrict, hmin (isPotentialAbsMajorized_powerNonlinearity s)⟩

/-- **Competing subcritical combined-power existence on $\mathbb{Z}^N$ ($N \ge 2$)**: for
$2 < s_1 < 2 + 4 / N$ and $s_1 < s_2$, the competing nonlinearity
$f(t) = |t|^{s_1 - 2} t - |t|^{s_2 - 2} t$ fails both `IsRayNonDecreasing` and
`IsUnionNonDecreasing`, yet has zero excitation threshold $m^* = 0$, strictly decreasing
ground-state energy curve $m \mapsto E_m$ on $(0, +\infty)$, and a strictly positive
Schwarz-symmetric normalized solution $(u, \lambda)$ achieving $E_m$ for every $m > 0$. -/
theorem competingPowerNonlinearity_subcritical_minimizer
    {N : ℕ} (hN : 2 ≤ N) {s₁ s₂ : ℝ}
    (hs₁ : 2 < s₁) (hsN : s₁ < 2 + 4 / (N : ℝ)) (hs₁₂ : s₁ < s₂) :
    ¬ IsRayNonDecreasing (powerNonlinearity s₁ - powerNonlinearity s₂) ∧
    ¬ IsUnionNonDecreasing (powerNonlinearity s₁ - powerNonlinearity s₂) ∧
    excitationThreshold N (powerNonlinearity s₁ - powerNonlinearity s₂) = 0 ∧
    StrictAntiOn (minEnergy N (powerNonlinearity s₁ - powerNonlinearity s₂)) (Set.Ioi 0) ∧
    ∀ m : ℝ, 0 < m →
      ∃ u ∈ massSphere N m,
        energyFunctional N (powerNonlinearity s₁ - powerNonlinearity s₂) u =
          minEnergy N (powerNonlinearity s₁ - powerNonlinearity s₂) m ∧
        ⇑u ∈ schwarzSymmetricSet N ∧
        (∀ x : Fin N → ℤ, 0 < u x) ∧
        ∃ lam : ℝ,
          IsNormalizedSolution N (powerNonlinearity s₁ - powerNonlinearity s₂) m u lam := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  obtain ⟨hf_cont, hf1, hf3, hsub, hf7⟩ :=
    competingPowerNonlinearity_subcritical hN1 hs₁ hsN hs₁₂
  obtain ⟨_, hstrict, _, hmin⟩ :=
    subcritical_minEnergy_strictAntiOn_and_minimizer hN1 hf_cont hf1 hf7
  exact ⟨not_isRayNonDecreasing_competingPowerNonlinearity hs₁ hs₁₂,
    not_isUnionNonDecreasing_competingPowerNonlinearity hs₁ hs₁₂,
    excitationThreshold_eq_zero_of_subcritical hN1 hf_cont hf1 hsub,
    hstrict, hmin hf3⟩

/-- **Logarithmic combined-power threshold minimizer on $\mathbb{Z}^N$ ($N \ge 2$)**: for
$s_1, s_2 > 2$, the nonlinearity $f(t) = |t|^{s_1 - 2} t + |t|^{s_2 - 2} t \ln(1 + |t|)$ has a
finite excitation threshold $m^* < +\infty$, admits no constrained minimizer on $S_m$ for
$0 < m < m^*$, and admits a strictly positive Schwarz-symmetric normalized solution $(u, \lambda)$
achieving $E_m$ for every $m > m^*$. -/
theorem combinedLogPowerNonlinearity_minimizer
    {N : ℕ} (hN : 2 ≤ N) {s₁ s₂ : ℝ} (hs₁ : 2 < s₁) (hs₂ : 2 < s₂) :
    let f := powerNonlinearity s₁ + logPowerNonlinearity s₂
    excitationThreshold N f < ⊤ ∧
    (∀ m : ℝ, 0 < m → ENNReal.ofReal m < excitationThreshold N f →
      ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m) ∧
    (∀ m : ℝ, 0 < m → excitationThreshold N f < ENNReal.ofReal m →
      ∃ u ∈ massSphere N m,
        energyFunctional N f u = minEnergy N f m ∧
        ⇑u ∈ schwarzSymmetricSet N ∧
        (∀ x : Fin N → ℤ, 0 < u x) ∧
        ∃ lam : ℝ, IsNormalizedSolution N f m u lam) := by
  intro f
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  obtain ⟨hf_cont, hf1, hf6, hf2, hf3, hf4⟩ :=
    combinedLogPowerNonlinearity_satisfies_f1_to_f4 N hs₁ hs₂
  obtain ⟨_, _, _, _, hach, _, _, hnonach⟩ :=
    minEnergy_threshold_dichotomy_of_ray hN hf_cont hf1
  exact ⟨excitationThreshold_lt_top_of_existsSupercriticalPoint hN1 hf_cont hf1 hf4,
    hnonach hf6, hach hf2 hf3⟩

/-- **Even pure-power threshold dichotomy on $\mathbb{Z}^N$ ($N \ge 2$)**: for
$s \ge 2 + 4 / N$, the even pure-power nonlinearity $f(t) = |t|^{s - 1}$ jointly satisfies
continuity, `IsZeroTangent`, `IsUnionNonDecreasing`, `IsUnionStrictlyIncreasing`,
`IsPotentialAbsMajorized`, `ExistsSupercriticalPoint N`, and `HasBoundedCriticalRatioAtZero N`,
yielding a finite positive excitation threshold $0 < m^* < +\infty$, non-achievement of $E_m$ for
$0 < m < m^*$, and attainment by a strictly positive Schwarz-symmetric normalized solution
$(u, \lambda)$ for every $m > m^*$. -/
theorem evenPowerNonlinearity_union_dichotomy
    {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 2 + 4 / (N : ℝ) ≤ s) :
    0 < excitationThreshold N (evenPowerNonlinearity s) ∧
    excitationThreshold N (evenPowerNonlinearity s) < ⊤ ∧
    (∀ m : ℝ, 0 < m → m < (excitationThreshold N (evenPowerNonlinearity s)).toReal →
      ¬ ∃ u ∈ massSphere N m,
        energyFunctional N (evenPowerNonlinearity s) u =
          minEnergy N (evenPowerNonlinearity s) m) ∧
    (∀ m : ℝ, (excitationThreshold N (evenPowerNonlinearity s)).toReal < m →
      ∃ u ∈ massSphere N m,
        energyFunctional N (evenPowerNonlinearity s) u =
          minEnergy N (evenPowerNonlinearity s) m ∧
        ⇑u ∈ schwarzSymmetricSet N ∧
        (∀ x : Fin N → ℤ, 0 < u x) ∧
        ∃ lam : ℝ, IsNormalizedSolution N (evenPowerNonlinearity s) m u lam) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  obtain ⟨hf_cont, hf1, hf6, hf2, hf3, hf4, hf5⟩ :=
    evenPowerNonlinearity_satisfies_union_f1_to_f6 hN1 hs
  obtain ⟨_, _, _, _, hach_union, hlt_sq, hpos_f5, hnonach_union⟩ :=
    minEnergy_threshold_dichotomy_of_union hN hf_cont hf1
  have hpos : 0 < excitationThreshold N (evenPowerNonlinearity s) := hpos_f5 hf5
  have hlt_top : excitationThreshold N (evenPowerNonlinearity s) < ⊤ := by
    obtain ⟨ζ, hζ⟩ := existsSupercriticalPoint_iff.mp hf4
    exact (hlt_sq ζ hζ).trans ENNReal.ofReal_lt_top
  obtain ⟨hnonach, _⟩ := dichotomy_at_toReal hN1 hf_cont hf1 hf2.monotoneOn_Ioi hf3 hpos hlt_top
    (hnonach_union hf6)
  have hfin : excitationThreshold N (evenPowerNonlinearity s) ≠ ⊤ := hlt_top.ne
  have htoReal_pos : 0 < (excitationThreshold N (evenPowerNonlinearity s)).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  have hofReal : ENNReal.ofReal (excitationThreshold N (evenPowerNonlinearity s)).toReal =
      excitationThreshold N (evenPowerNonlinearity s) := ENNReal.ofReal_toReal hfin
  refine ⟨hpos, hlt_top, hnonach, fun m hm_gt ↦ ?_⟩
  have hm_pos : 0 < m := htoReal_pos.trans hm_gt
  exact hach_union hf2 hf3 m hm_pos (hofReal ▸ (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr hm_gt)

end ConcreteInstantiations

end Papers.arxiv_2507_01591
