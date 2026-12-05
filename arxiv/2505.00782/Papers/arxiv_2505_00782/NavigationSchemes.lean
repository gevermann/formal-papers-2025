module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max M. Chumley, Firas A. Khasawneh,
   "Dynamical System Parameter Path Optimization using Persistent Homology", arXiv:2505.00782,
   https://arxiv.org/abs/2505.00782v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2505_00782.CostLibrary

/-!
# Derivative-Free Global and Local Parameter-Space Navigation Schemes

This module formalizes Section 3 (`\label{sec:preliminary_path}`, Global Sampling and Local
Sampling derivative-free parameter-space navigation schemes, Lorenz $(\rho, \sigma)$ parameter
slice, and window-based directional confidence regions) of Max M. Chumley and Firas A. Khasawneh,
*Dynamical System Parameter Path Optimization using Persistent Homology* (`arXiv:2505.00782v1`),
under standard Lean axioms.

## Main declarations

- **Rectangular parameter boxes and Lorenz $(\rho, \sigma)$ parameter slice**:
  - `Papers.arxiv_2505_00782.paramBox`, `Papers.arxiv_2505_00782.isClosed_paramBox`,
    `Papers.arxiv_2505_00782.isCompact_paramBox`, `Papers.arxiv_2505_00782.convex_paramBox`,
    `Papers.arxiv_2505_00782.nonempty_paramBox_iff`.
  - `Papers.arxiv_2505_00782.lorenzPrelimBeta`, `Papers.arxiv_2505_00782.lorenzPrelimField`,
    `Papers.arxiv_2505_00782.lorenzPrelimMin`, `Papers.arxiv_2505_00782.lorenzPrelimMax`,
    `Papers.arxiv_2505_00782.lorenzPrelimDomain`, `Papers.arxiv_2505_00782.lorenzPrelimStart`,
    `Papers.arxiv_2505_00782.lorenzPrelimOpt`, `Papers.arxiv_2505_00782.lorenzPrelimStepSize`,
    `Papers.arxiv_2505_00782.lorenzPrelimSteps`, and
    `Papers.arxiv_2505_00782.dist_lorenzPrelimStart_opt_lt_budget`.
- **Global Sampling navigation scheme**:
  - `Papers.arxiv_2505_00782.globalSearchMin`, `Papers.arxiv_2505_00782.globalSearchMax`,
    `Papers.arxiv_2505_00782.globalSearchBox`, `Papers.arxiv_2505_00782.globalSearchBox_zero`,
    `Papers.arxiv_2505_00782.globalSearchBox_self`,
    `Papers.arxiv_2505_00782.mem_globalSearchBox_start`,
    `Papers.arxiv_2505_00782.globalSearchBox_mono`,
    `Papers.arxiv_2505_00782.globalSearchBox_subset_paramBox`,
    `Papers.arxiv_2505_00782.isCompact_globalSearchBox`,
    `Papers.arxiv_2505_00782.exists_isMaxOn_globalSearchBox`,
    `Papers.arxiv_2505_00782.exists_isMaxOn_diagramMaxPers_globalSearchBox`, and
    `Papers.arxiv_2505_00782.sSup_image_globalSearchBox_mono`.
  - `Papers.arxiv_2505_00782.unitStepDir`, `Papers.arxiv_2505_00782.navStep`,
    `Papers.arxiv_2505_00782.globalNavPath`, `Papers.arxiv_2505_00782.navStep_mem_paramBox`,
    `Papers.arxiv_2505_00782.dist_navStep_target`,
    `Papers.arxiv_2505_00782.dist_globalNavPath_const_target`,
    `Papers.arxiv_2505_00782.printedGlobalStep`, and
    `Papers.arxiv_2505_00782.printedGlobalStep_not_mem_lorenzPrelimDomain`.
- **Local Sampling trust-region scheme and directional confidence factor**:
  - `Papers.arxiv_2505_00782.printedLocalSearchBox`,
    `Papers.arxiv_2505_00782.printedLocalSearchBox_lorenzStart_eq_empty`,
    `Papers.arxiv_2505_00782.printedLocalSearchBox_lorenzStart_disjoint_domain`.
  - `Papers.arxiv_2505_00782.localTrustMin`, `Papers.arxiv_2505_00782.localTrustMax`,
    `Papers.arxiv_2505_00782.localTrustBox`, `Papers.arxiv_2505_00782.mem_localTrustBox_self`,
    `Papers.arxiv_2505_00782.localTrustBox_subset_paramBox`,
    `Papers.arxiv_2505_00782.localTrustBox_zero`, `Papers.arxiv_2505_00782.localTrustBox_one`,
    `Papers.arxiv_2505_00782.localTrustBox_antitone`,
    `Papers.arxiv_2505_00782.dist_le_of_mem_localTrustBox`, and
    `Papers.arxiv_2505_00782.exists_isMaxOn_localTrustBox`.
  - `Papers.arxiv_2505_00782.scalarMean`, `Papers.arxiv_2505_00782.scalarVar`,
    `Papers.arxiv_2505_00782.scalarStd`, `Papers.arxiv_2505_00782.windowCoordMean`,
    `Papers.arxiv_2505_00782.windowCoordVar`, `Papers.arxiv_2505_00782.windowCoordStd`,
    `Papers.arxiv_2505_00782.directionConfidence`,
    `Papers.arxiv_2505_00782.scalarStd_eq_one_iff_half_split`,
    `Papers.arxiv_2505_00782.windowCoordStd_eq_one_iff_half_split`,
    `Papers.arxiv_2505_00782.scalarStd_odd_lt_one`,
    `Papers.arxiv_2505_00782.scalarStd_five_pm_one_le`,
    `Papers.arxiv_2505_00782.scalarStd_five_pm_one_attained`,
    `Papers.arxiv_2505_00782.directionConfidence_mem_Icc`,
    `Papers.arxiv_2505_00782.directionConfidence_const_eq_one`, and
    `Papers.arxiv_2505_00782.directionConfidence_eq_zero_iff`.

## Source correspondence

- `Sections/methods.tex` (`\label{sec:preliminary_path}`,
  lines 119–148, Fig. 5 `\label{fig:lorenz_paths}`):
  - Lines 130–133, 139: `lorenzPrelimBeta`, `lorenzPrelimField`, `lorenzPrelimDomain`,
    `lorenzPrelimStart`, `lorenzPrelimOpt`, `lorenzPrelimStepSize`, `lorenzPrelimSteps`, and
    `dist_lorenzPrelimStart_opt_lt_budget`.
  - Lines 137–140: `globalSearchBox`, `globalSearchBox_zero`, `globalSearchBox_self`,
    `globalSearchBox_mono`, `exists_isMaxOn_globalSearchBox`, `unitStepDir`, `navStep`,
    `globalNavPath`, `navStep_mem_paramBox`, and `dist_navStep_target`.
  - Lines 141–145: `printedLocalSearchBox`, `localTrustBox`, `localTrustBox_zero`,
    `localTrustBox_one`, `localTrustBox_antitone`, `windowCoordMean`, `windowCoordVar`,
    `windowCoordStd`, `directionConfidence`, `windowCoordStd_eq_one_iff_half_split`,
    `scalarStd_five_pm_one_le`, and `directionConfidence_mem_Icc`.

## Formalization Notes

- In §3.1 (`Sections/methods.tex`, line 138, `arXiv:2505.00782v1`), the Global Sampling step update
  is printed as $(x_k, y_k) = \alpha \hat{\mu}$, omitting the basepoint translation
  $\mu_{k-1} + \alpha \hat{\mu}$. Because $\|\hat{\mu}\| \le 1$, the printed vector
  $\alpha \hat{\mu}$ always lies in $\overline{B}(0, |\alpha|)$; on the paper's Lorenz setup
  ($\Omega = [80, 300] \times [4, 50]$, $\mu_0 = (153, 45)$, $\mu^* = (300, 4)$, $\alpha = 0.1$),
  $\alpha \hat{\mu}$ exits $\Omega$ on the first step
  (`printedGlobalStep_not_mem_lorenzPrelimDomain`), whereas $\mu_{k-1} + \alpha \hat{\mu}$
  (`navStep`) stays inside $\Omega$ (`navStep_lorenzPrelimStart_mem_domain`).
- In §3.1 (`Sections/methods.tex`, line 142, `arXiv:2505.00782v1`), the Local Sampling trust region
  is printed as
  $\Omega_k = \{(x, y) \in (1 - \gamma)[x_{k-1} - x_{\min},\, x_{\max} - x_{k-1}] \times
    (1 - \gamma)[y_{k-1} - y_{\min},\, y_{\max} - y_{k-1}]\}$, omitting the basepoint $(x_{k-1},
  y_{k-1})$. At $(x_0, y_0) = (153, 45)$ in $[80, 300] \times [4, 50]$, $y_0 - y_{\min} = 41 >
  5 = y_{\max} - y_0$, so the printed second-coordinate interval is empty for all $\gamma \in
  [0, 1)$ (`printedLocalSearchBox_lorenzStart_eq_empty`), equals $\{(0, 0)\} \not\subset \Omega$ at
  $\gamma = 1$, and is disjoint from $\Omega$ for all $\gamma \in [0, 1]$
  (`printedLocalSearchBox_lorenzStart_disjoint_domain`). Restoring the basepoint gives the centered
  box $[\gamma \mu_{k-1, i} + (1 - \gamma) \mu_{\min, i},\,
  \gamma \mu_{k-1, i} + (1 - \gamma) \mu_{\max, i}]$ (`localTrustBox`), which contains $\mu_{k-1}$,
  stays inside $\Omega$, equals $\Omega$ at $\gamma = 0$, and shrinks to $\{\mu_{k-1}\}$ at
  $\gamma = 1$.
- Note on §3.1 (`Sections/methods.tex`, line 143): the $50\%$-at-$-1$ / $50\%$-at-$+1$ attainment
  of unit componentwise standard deviation holds verbatim for even window lengths $p = 2m$
  (`windowCoordStd_eq_one_iff_half_split`); for odd window lengths $p = 2m + 1$ (such as $p = 5$),
  $\sigma_i \le 1$ remains valid (`windowCoordStd_le_one`) while parity forces $\sigma_i < 1$
  (`scalarStd_odd_lt_one`), with $p = 5$ attaining maximum $\sqrt{24/25} = 2\sqrt{6}/5$ on binary
  $\pm 1$ sequences (`scalarStd_five_pm_one_le`, `scalarStd_five_pm_one_attained`).
-/

@[expose] public section

noncomputable section

open AlgebraicTopology Filter Finset Real Set WithLp
open scoped BigOperators NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_00782

/-! ### 1. Rectangular Parameter Boxes and Lorenz $(\rho, \sigma)$ Parameter Slice -/

section ParameterBoxes

/-- Closed $D$-dimensional rectangular parameter box
$\{\mu \in \mathbb{R}^D \mid \forall i,\, \mu_{\min, i} \le \mu_i \le \mu_{\max, i}\}$. -/
def paramBox {D : ℕ} (μMin μMax : EuclideanSpace ℝ (Fin D)) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {μ | ∀ i, μMin i ≤ μ i ∧ μ i ≤ μMax i}

lemma paramBox_def {D : ℕ} (μMin μMax : EuclideanSpace ℝ (Fin D)) :
    paramBox μMin μMax = {μ | ∀ i, μMin i ≤ μ i ∧ μ i ≤ μMax i} := rfl

@[simp, grind =]
lemma mem_paramBox_iff {D : ℕ} {μMin μMax μ : EuclideanSpace ℝ (Fin D)} :
    μ ∈ paramBox μMin μMax ↔ ∀ i, μMin i ≤ μ i ∧ μ i ≤ μMax i := Iff.rfl

/-- Every rectangular parameter box `paramBox μMin μMax` is closed in `EuclideanSpace ℝ (Fin D)`. -/
theorem isClosed_paramBox {D : ℕ} (μMin μMax : EuclideanSpace ℝ (Fin D)) :
    IsClosed (paramBox μMin μMax) := by
  have heq : paramBox μMin μMax =
      ⋂ i : Fin D, (fun μ : EuclideanSpace ℝ (Fin D) ↦ μ i) ⁻¹' Set.Icc (μMin i) (μMax i) := by
    ext μ; simp [paramBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Every rectangular parameter box `paramBox μMin μMax` is compact in
`EuclideanSpace ℝ (Fin D)`. -/
theorem isCompact_paramBox {D : ℕ} (μMin μMax : EuclideanSpace ℝ (Fin D)) :
    IsCompact (paramBox μMin μMax) := by
  have heq : paramBox μMin μMax =
      (PiLp.homeomorph 2 (fun _ : Fin D ↦ ℝ)).symm ''
        (Set.univ.pi fun i ↦ Set.Icc (μMin i) (μMax i)) := by
    ext μ
    exact ⟨fun hμ ↦ ⟨ofLp μ, fun i _ ↦ hμ i, rfl⟩, fun ⟨_, hv, h⟩ i ↦ h ▸ hv i (Set.mem_univ i)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.homeomorph 2 _).symm.continuous

/-- Every rectangular parameter box `paramBox μMin μMax` is convex over $\mathbb{R}$. -/
theorem convex_paramBox {D : ℕ} (μMin μMax : EuclideanSpace ℝ (Fin D)) :
    Convex ℝ (paramBox μMin μMax) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hx₁, hx₂⟩ := hx i
  obtain ⟨hy₁, hy₂⟩ := hy i
  have hlo : a * μMin i + b * μMin i ≤ a * x i + b * y i :=
    add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hy₁ hb)
  have hhi : a * x i + b * y i ≤ a * μMax i + b * μMax i :=
    add_le_add (mul_le_mul_of_nonneg_left hx₂ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
  have h1 : a * μMin i + b * μMin i = μMin i := by rw [← add_mul, hab, one_mul]
  have h2 : a * μMax i + b * μMax i = μMax i := by rw [← add_mul, hab, one_mul]
  exact ⟨h1 ▸ hlo, hhi.trans_eq h2⟩

/-- Characterization of nonemptiness of `paramBox μMin μMax` by coordinatewise order
$\forall i,\, \mu_{\min, i} \le \mu_{\max, i}$. -/
@[simp, grind =]
theorem nonempty_paramBox_iff {D : ℕ} {μMin μMax : EuclideanSpace ℝ (Fin D)} :
    (paramBox μMin μMax).Nonempty ↔ ∀ i, μMin i ≤ μMax i :=
  ⟨fun ⟨_, hμ⟩ i ↦ (hμ i).1.trans (hμ i).2, fun h ↦ ⟨μMin, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- Degenerate parameter box with equal lower and upper corners collapses to a singleton. -/
@[simp, grind =]
theorem paramBox_self {D : ℕ} (μ : EuclideanSpace ℝ (Fin D)) :
    paramBox μ μ = {μ} := by
  ext x
  simp only [mem_paramBox_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ PiLp.ext fun i ↦ le_antisymm (h i).2 (h i).1, fun h i ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Coordinatewise inclusion monotonicity of `paramBox`. -/
theorem paramBox_mono {D : ℕ} {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin D)}
    (ha : ∀ i, a₂ i ≤ a₁ i) (hb : ∀ i, b₁ i ≤ b₂ i) :
    paramBox a₁ b₁ ⊆ paramBox a₂ b₂ :=
  fun _ hμ i ↦ ⟨(ha i).trans (hμ i).1, (hμ i).2.trans (hb i)⟩

/-- Fixed geometric parameter $\beta = 8/3$ of the Lorenz system in the two-dimensional
$(\rho, \sigma)$ parameter-navigation benchmark. -/
def lorenzPrelimBeta : ℝ := 8 / 3

@[simp, grind =]
lemma lorenzPrelimBeta_eq : lorenzPrelimBeta = 8 / 3 := rfl

/-- Lorenz three-dimensional state-space vector field
$(\sigma(y - x),\, x(\rho - z) - y,\, x y - \beta z)$ parameterized by
$\mu = (\rho, \sigma) \in \mathbb{R}^2$ on the slice $\beta = 8/3$. -/
def lorenzPrelimField (μ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[μ 1 * (x 1 - x 0), x 0 * (μ 0 - x 2) - x 1, x 0 * x 1 - lorenzPrelimBeta * x 2]

/-- Equilibrium of `lorenzPrelimField` at the state-space origin for every parameter pair
$\mu = (\rho, \sigma)$. -/
@[simp, grind =]
theorem lorenzPrelimField_zero (μ : EuclideanSpace ℝ (Fin 2)) :
    lorenzPrelimField μ 0 = 0 := by
  ext i; fin_cases i <;> simp [lorenzPrelimField]

/-- Lower corner $(\rho_{\min}, \sigma_{\min}) = (80, 4)$ of the Lorenz parameter domain. -/
def lorenzPrelimMin : EuclideanSpace ℝ (Fin 2) := !₂[80, 4]

/-- Upper corner $(\rho_{\max}, \sigma_{\max}) = (300, 50)$ of the Lorenz parameter domain. -/
def lorenzPrelimMax : EuclideanSpace ℝ (Fin 2) := !₂[300, 50]

/-- Two-dimensional Lorenz $(\rho, \sigma)$ parameter domain $[80, 300] \times [4, 50]$. -/
def lorenzPrelimDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  paramBox lorenzPrelimMin lorenzPrelimMax

lemma lorenzPrelimDomain_def :
    lorenzPrelimDomain = paramBox lorenzPrelimMin lorenzPrelimMax := rfl

/-- Initial parameter vector $(\rho_0, \sigma_0) = (153, 45)$ for Lorenz path navigation. -/
def lorenzPrelimStart : EuclideanSpace ℝ (Fin 2) := !₂[153, 45]

/-- Target parameter vector $(\rho^*, \sigma^*) = (300, 4)$ maximizing one-dimensional persistence
lifetime over $[80, 300] \times [4, 50]$. -/
def lorenzPrelimOpt : EuclideanSpace ℝ (Fin 2) := !₂[300, 4]

/-- Constant Euclidean step size $\alpha = 1/10$ used in the Lorenz preliminary navigation paths. -/
def lorenzPrelimStepSize : ℝ := 1 / 10

@[simp, grind =]
lemma lorenzPrelimStepSize_eq : lorenzPrelimStepSize = 1 / 10 := rfl

/-- Total path step budget $N = 2500$ used in the Lorenz preliminary navigation paths. -/
def lorenzPrelimSteps : ℕ := 2500

@[simp, grind =]
lemma lorenzPrelimSteps_eq : lorenzPrelimSteps = 2500 := rfl

/-- Compactness of `lorenzPrelimDomain`. -/
theorem isCompact_lorenzPrelimDomain : IsCompact lorenzPrelimDomain :=
  isCompact_paramBox lorenzPrelimMin lorenzPrelimMax

/-- Convexity of `lorenzPrelimDomain`. -/
theorem convex_lorenzPrelimDomain : Convex ℝ lorenzPrelimDomain :=
  convex_paramBox lorenzPrelimMin lorenzPrelimMax

/-- The starting point $(153, 45)$ lies inside `lorenzPrelimDomain = [80, 300] × [4, 50]`. -/
theorem lorenzPrelimStart_mem_domain : lorenzPrelimStart ∈ lorenzPrelimDomain := by
  intro i; fin_cases i <;> simp [lorenzPrelimStart, lorenzPrelimMin, lorenzPrelimMax] <;> norm_num

/-- The target point $(300, 4)$ lies inside `lorenzPrelimDomain = [80, 300] × [4, 50]`. -/
theorem lorenzPrelimOpt_mem_domain : lorenzPrelimOpt ∈ lorenzPrelimDomain := by
  intro i; fin_cases i <;> simp [lorenzPrelimOpt, lorenzPrelimMin, lorenzPrelimMax] <;> norm_num

/-- Distinctness of the Lorenz starting and target parameter vectors. -/
theorem lorenzPrelimStart_ne_opt : lorenzPrelimStart ≠ lorenzPrelimOpt := by
  intro h
  have h0 : lorenzPrelimStart 0 = lorenzPrelimOpt 0 := congrArg (fun v ↦ v 0) h
  simp [lorenzPrelimStart, lorenzPrelimOpt] at h0

/-- Exact squared Euclidean distance $(153 - 300)^2 + (45 - 4)^2 = 23290$ between
`lorenzPrelimStart` and `lorenzPrelimOpt`. -/
theorem dist_sq_lorenzPrelimStart_opt :
    dist lorenzPrelimStart lorenzPrelimOpt ^ 2 = 23290 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [lorenzPrelimStart, lorenzPrelimOpt]
  norm_num

/-- Exact Euclidean distance $\|(153, 45) - (300, 4)\|_2 = \sqrt{23290}$. -/
theorem dist_lorenzPrelimStart_opt_eq_sqrt :
    dist lorenzPrelimStart lorenzPrelimOpt = Real.sqrt 23290 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_lorenzPrelimStart_opt]

/-- Tight integer enclosure $152 < \mathrm{dist}(\mu_0, \mu^*) < 153$ for the Lorenz start-to-target
Euclidean distance $\sqrt{23290}$. -/
theorem dist_lorenzPrelimStart_opt_bounds :
    152 < dist lorenzPrelimStart lorenzPrelimOpt ∧
      dist lorenzPrelimStart lorenzPrelimOpt < 153 := by
  rw [dist_lorenzPrelimStart_opt_eq_sqrt]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 152)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 153)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Path-budget sufficiency for Lorenz parameter navigation: the Euclidean distance
$\sqrt{23290} < 153$ from $(153, 45)$ to $(300, 4)$ is strictly less than the total path length
budget $2500 \times 0.1 = 250$. -/
theorem dist_lorenzPrelimStart_opt_lt_budget :
    dist lorenzPrelimStart lorenzPrelimOpt <
      (lorenzPrelimSteps : ℝ) * lorenzPrelimStepSize := by
  have hlt := dist_lorenzPrelimStart_opt_bounds.2
  simp only [lorenzPrelimSteps_eq, lorenzPrelimStepSize_eq, Nat.cast_ofNat]
  linarith

end ParameterBoxes

/-! ### 2. Global Sampling Navigation Scheme -/

section GlobalSampling

/-- Lower corner of the Global Sampling fractional search box $\Omega_k$ at step $k$ of $N$:
coordinate $i$ equals $((N - k) \mu_{0, i} + k \mu_{\min, i}) / N$. -/
def globalSearchMin {D : ℕ} (μMin μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) :
    EuclideanSpace ℝ (Fin D) :=
  toLp 2 fun i ↦ (((N : ℝ) - (k : ℝ)) * μ₀ i + (k : ℝ) * μMin i) / (N : ℝ)

@[simp, grind =]
lemma globalSearchMin_apply {D : ℕ} (μMin μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) (i : Fin D) :
    globalSearchMin μMin μ₀ N k i =
      (((N : ℝ) - (k : ℝ)) * μ₀ i + (k : ℝ) * μMin i) / (N : ℝ) := rfl

/-- Upper corner of the Global Sampling fractional search box $\Omega_k$ at step $k$ of $N$:
coordinate $i$ equals $((N - k) \mu_{0, i} + k \mu_{\max, i}) / N$. -/
def globalSearchMax {D : ℕ} (μMax μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) :
    EuclideanSpace ℝ (Fin D) :=
  toLp 2 fun i ↦ (((N : ℝ) - (k : ℝ)) * μ₀ i + (k : ℝ) * μMax i) / (N : ℝ)

@[simp, grind =]
lemma globalSearchMax_apply {D : ℕ} (μMax μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) (i : Fin D) :
    globalSearchMax μMax μ₀ N k i =
      (((N : ℝ) - (k : ℝ)) * μ₀ i + (k : ℝ) * μMax i) / (N : ℝ) := rfl

/-- Global Sampling search box $\Omega_k \subseteq \mathbb{R}^D$ at step $k$ out of $N$, growing as
a convex interpolation from $\{\mu_0\}$ at $k = 0$ to `paramBox μMin μMax` at $k = N$. -/
def globalSearchBox {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  paramBox (globalSearchMin μMin μ₀ N k) (globalSearchMax μMax μ₀ N k)

lemma globalSearchBox_def {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) :
    globalSearchBox μMin μMax μ₀ N k =
      paramBox (globalSearchMin μMin μ₀ N k) (globalSearchMax μMax μ₀ N k) := rfl

@[simp, grind =]
lemma mem_globalSearchBox_iff {D : ℕ} {μMin μMax μ₀ μ : EuclideanSpace ℝ (Fin D)} {N k : ℕ} :
    μ ∈ globalSearchBox μMin μMax μ₀ N k ↔
      ∀ i, (((N : ℝ) - (k : ℝ)) * μ₀ i + (k : ℝ) * μMin i) / (N : ℝ) ≤ μ i ∧
        μ i ≤ (((N : ℝ) - (k : ℝ)) * μ₀ i + (k : ℝ) * μMax i) / (N : ℝ) := Iff.rfl

/-- Coordinate width of `globalSearchBox` at step $k$ equals
$(k / N)(\mu_{\max, i} - \mu_{\min, i})$ for $0 < N$. -/
theorem globalSearchMax_sub_min {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D))
    {N : ℕ} (hN : 0 < N) (k : ℕ) (i : Fin D) :
    globalSearchMax μMax μ₀ N k i - globalSearchMin μMin μ₀ N k i =
      ((k : ℝ) / (N : ℝ)) * (μMax i - μMin i) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [globalSearchMax_apply, globalSearchMin_apply]
  field_simp [hN_ne]
  ring

/-- Closedness of `globalSearchBox`. -/
theorem isClosed_globalSearchBox {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) :
    IsClosed (globalSearchBox μMin μMax μ₀ N k) :=
  isClosed_paramBox _ _

/-- Compactness of `globalSearchBox`. -/
theorem isCompact_globalSearchBox {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) :
    IsCompact (globalSearchBox μMin μMax μ₀ N k) :=
  isCompact_paramBox _ _

/-- Convexity of `globalSearchBox`. -/
theorem convex_globalSearchBox {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)) (N k : ℕ) :
    Convex ℝ (globalSearchBox μMin μMax μ₀ N k) :=
  convex_paramBox _ _

/-- At $k = 0$ ($0 < N$), `globalSearchBox` collapses to the singleton $\{\mu_0\}$. -/
theorem globalSearchBox_zero {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D))
    {N : ℕ} (hN : 0 < N) :
    globalSearchBox μMin μMax μ₀ N 0 = {μ₀} := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmin : globalSearchMin μMin μ₀ N 0 = μ₀ := by
    ext i; simp [globalSearchMin_apply, mul_div_cancel_left₀ _ hN_ne]
  have hmax : globalSearchMax μMax μ₀ N 0 = μ₀ := by
    ext i; simp [globalSearchMax_apply, mul_div_cancel_left₀ _ hN_ne]
  rw [globalSearchBox_def, hmin, hmax, paramBox_self]

/-- At the final step $k = N$ ($0 < N$), `globalSearchBox` fills the entire global parameter box
`paramBox μMin μMax`. -/
theorem globalSearchBox_self {D : ℕ} (μMin μMax μ₀ : EuclideanSpace ℝ (Fin D))
    {N : ℕ} (hN : 0 < N) :
    globalSearchBox μMin μMax μ₀ N N = paramBox μMin μMax := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmin : globalSearchMin μMin μ₀ N N = μMin := by
    ext i; simp [globalSearchMin_apply, mul_div_cancel_left₀ _ hN_ne]
  have hmax : globalSearchMax μMax μ₀ N N = μMax := by
    ext i; simp [globalSearchMax_apply, mul_div_cancel_left₀ _ hN_ne]
  rw [globalSearchBox_def, hmin, hmax]

/-- Whenever $\mu_0 \in \mathrm{paramBox}(\mu_{\min}, \mu_{\max})$ and $0 < N$, the starting point
$\mu_0$ belongs to `globalSearchBox μMin μMax μ₀ N k` for every step index $k$. -/
theorem mem_globalSearchBox_start {D : ℕ} {μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)}
    (hμ₀ : μ₀ ∈ paramBox μMin μMax) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    μ₀ ∈ globalSearchBox μMin μMax μ₀ N k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  intro i
  simp only [globalSearchMin_apply, globalSearchMax_apply]
  obtain ⟨hlo, hhi⟩ := hμ₀ i
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hN_pos]
    linarith [mul_le_mul_of_nonneg_left hlo hk_nn]
  · rw [le_div_iff₀ hN_pos]
    linarith [mul_le_mul_of_nonneg_left hhi hk_nn]

/-- Nonemptiness of `globalSearchBox μMin μMax μ₀ N k` for $\mu_0 \in \mathrm{paramBox}(\mu_{\min},
\mu_{\max})$ and $0 < N$. -/
theorem nonempty_globalSearchBox {D : ℕ} {μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)}
    (hμ₀ : μ₀ ∈ paramBox μMin μMax) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (globalSearchBox μMin μMax μ₀ N k).Nonempty :=
  ⟨μ₀, mem_globalSearchBox_start hμ₀ hN k⟩

/-- Monotonicity of the Global Sampling search region: for $\mu_0 \in \mathrm{paramBox}(\mu_{\min},
\mu_{\max})$, $0 < N$, and $k_1 \le k_2$, `globalSearchBox ... k₁ ⊆ globalSearchBox ... k₂`. -/
theorem globalSearchBox_mono {D : ℕ} {μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)}
    (hμ₀ : μ₀ ∈ paramBox μMin μMax) {N k₁ k₂ : ℕ} (hN : 0 < N) (hk : k₁ ≤ k₂) :
    globalSearchBox μMin μMax μ₀ N k₁ ⊆ globalSearchBox μMin μMax μ₀ N k₂ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk_diff : (0 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  refine paramBox_mono (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [globalSearchMin_apply]
    rw [div_le_div_iff_of_pos_right hN_pos]
    linarith [mul_nonneg hk_diff (sub_nonneg.mpr (hμ₀ i).1)]
  · simp only [globalSearchMax_apply]
    rw [div_le_div_iff_of_pos_right hN_pos]
    linarith [mul_nonneg hk_diff (sub_nonneg.mpr (hμ₀ i).2)]

/-- Every Global Sampling search box $\Omega_k$ ($0 < N$, $k \le N$) is contained in the global
parameter box `paramBox μMin μMax` whenever $\mu_0 \in \mathrm{paramBox}(\mu_{\min}, \mu_{\max})$.
-/
theorem globalSearchBox_subset_paramBox {D : ℕ} {μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)}
    (hμ₀ : μ₀ ∈ paramBox μMin μMax) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    globalSearchBox μMin μMax μ₀ N k ⊆ paramBox μMin μMax := by
  simpa [globalSearchBox_self μMin μMax μ₀ hN] using globalSearchBox_mono hμ₀ hN hk

/-- Existence of a global maximizer $\mu^* \in \Omega_k$ for any objective $f$ continuous on
`globalSearchBox μMin μMax μ₀ N k` ($0 < N$, $\mu_0 \in \mathrm{paramBox}(\mu_{\min}, \mu_{\max})$).
-/
theorem exists_isMaxOn_globalSearchBox {D : ℕ} {μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)}
    (hμ₀ : μ₀ ∈ paramBox μMin μMax) {N : ℕ} (hN : 0 < N) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContinuousOn f (globalSearchBox μMin μMax μ₀ N k)) :
    ∃ μStar ∈ globalSearchBox μMin μMax μ₀ N k,
      IsMaxOn f (globalSearchBox μMin μMax μ₀ N k) μStar :=
  (isCompact_globalSearchBox μMin μMax μ₀ N k).exists_isMaxOn
    (nonempty_globalSearchBox hμ₀ hN k) hf

/-- Specialization of `exists_isMaxOn_globalSearchBox` to maximum persistence
`fun μ ↦ diagramMaxPers (diagMap μ)` for any parameter-to-diagram map `diagMap` continuous on
`paramBox μMin μMax`. -/
theorem exists_isMaxOn_diagramMaxPers_globalSearchBox {D : ℕ} {ι : Type*} [Fintype ι]
    {μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)} (hμ₀ : μ₀ ∈ paramBox μMin μMax)
    {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {diagMap : EuclideanSpace ℝ (Fin D) → ι → ℝ × ℝ}
    (hdiag : ContinuousOn diagMap (paramBox μMin μMax)) :
    ∃ μStar ∈ globalSearchBox μMin μMax μ₀ N k,
      IsMaxOn (fun μ ↦ diagramMaxPers (diagMap μ))
        (globalSearchBox μMin μMax μ₀ N k) μStar :=
  exists_isMaxOn_globalSearchBox hμ₀ hN k
    (lipschitzWith_diagramMaxPers.continuous.comp_continuousOn
      (hdiag.mono (globalSearchBox_subset_paramBox hμ₀ hN hk)))

/-- Monotonicity of step-wise optimal objective values across Global Sampling steps: for
$k_1 \le k_2 \le N$ ($0 < N$) and any continuous objective $f$ on `paramBox μMin μMax`,
$\sup_{\Omega_{k_1}} f \le \sup_{\Omega_{k_2}} f$. -/
theorem sSup_image_globalSearchBox_mono {D : ℕ} {μMin μMax μ₀ : EuclideanSpace ℝ (Fin D)}
    (hμ₀ : μ₀ ∈ paramBox μMin μMax) {N k₁ k₂ : ℕ} (hN : 0 < N) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContinuousOn f (paramBox μMin μMax)) :
    sSup (f '' globalSearchBox μMin μMax μ₀ N k₁) ≤
      sSup (f '' globalSearchBox μMin μMax μ₀ N k₂) := by
  have hsub := globalSearchBox_mono hμ₀ hN hk₁₂
  have hbdd₂ : BddAbove (f '' globalSearchBox μMin μMax μ₀ N k₂) :=
    ((isCompact_globalSearchBox μMin μMax μ₀ N k₂).image_of_continuousOn
      (hf.mono (globalSearchBox_subset_paramBox hμ₀ hN hk₂))).bddAbove
  exact csSup_le_csSup hbdd₂ ((nonempty_globalSearchBox hμ₀ hN k₁).image f)
    (Set.image_mono hsub)

/-- Unit step direction $\hat{\mu} = (\mu_{\mathrm{target}} - \mu_{\mathrm{prev}}) /
\|\mu_{\mathrm{target}} - \mu_{\mathrm{prev}}\|$, returning $0$ when
$\mu_{\mathrm{target}} = \mu_{\mathrm{prev}}$. -/
def unitStepDir {D : ℕ} (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  if μTarget = μPrev then 0 else ‖μTarget - μPrev‖⁻¹ • (μTarget - μPrev)

lemma unitStepDir_def {D : ℕ} (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    unitStepDir μPrev μTarget =
      if μTarget = μPrev then 0 else ‖μTarget - μPrev‖⁻¹ • (μTarget - μPrev) := rfl

@[simp, grind =]
theorem unitStepDir_self {D : ℕ} (μ : EuclideanSpace ℝ (Fin D)) :
    unitStepDir μ μ = 0 := by simp [unitStepDir]

theorem unitStepDir_of_ne {D : ℕ} {μPrev μTarget : EuclideanSpace ℝ (Fin D)}
    (hne : μTarget ≠ μPrev) :
    unitStepDir μPrev μTarget = ‖μTarget - μPrev‖⁻¹ • (μTarget - μPrev) := by
  simp [unitStepDir, hne]

/-- Exact unit norm $\|\hat{\mu}\| = 1$ whenever $\mu_{\mathrm{target}} \ne \mu_{\mathrm{prev}}$. -/
theorem norm_unitStepDir_eq_one {D : ℕ} {μPrev μTarget : EuclideanSpace ℝ (Fin D)}
    (hne : μTarget ≠ μPrev) :
    ‖unitStepDir μPrev μTarget‖ = 1 := by
  have hpos : 0 < ‖μTarget - μPrev‖ := norm_sub_pos_iff.mpr hne
  rw [unitStepDir_of_ne hne, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Unconditional unit-ball bound $\|\hat{\mu}\| \le 1$ on `unitStepDir`. -/
theorem norm_unitStepDir_le_one {D : ℕ} (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    ‖unitStepDir μPrev μTarget‖ ≤ 1 := by
  by_cases h : μTarget = μPrev
  · subst h; simp
  · exact (norm_unitStepDir_eq_one h).le

@[simp, grind =]
theorem unitStepDir_eq_zero_iff {D : ℕ} {μPrev μTarget : EuclideanSpace ℝ (Fin D)} :
    unitStepDir μPrev μTarget = 0 ↔ μTarget = μPrev := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ unitStepDir_self μPrev⟩
  by_contra hne
  have h1 := norm_unitStepDir_eq_one hne
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- Additive parameter-space navigation step $\mu_{\mathrm{prev}} + \alpha \hat{\mu}$, remaining
at $\mu_{\mathrm{prev}}$ when $\mu_{\mathrm{target}} = \mu_{\mathrm{prev}}$. -/
def navStep {D : ℕ} (α : ℝ) (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  μPrev + α • unitStepDir μPrev μTarget

@[simp, grind =]
lemma navStep_apply {D : ℕ} (α : ℝ) (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    navStep α μPrev μTarget = μPrev + α • unitStepDir μPrev μTarget := rfl

/-- Stationarity of `navStep` when the local maximizer coincides with the current point. -/
theorem navStep_self {D : ℕ} (α : ℝ) (μ : EuclideanSpace ℝ (Fin D)) :
    navStep α μ μ = μ := by simp [navStep]

/-- Zero step size leaves the current iterate `μPrev` unchanged under `navStep`. -/
theorem navStep_zero {D : ℕ} (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    navStep 0 μPrev μTarget = μPrev := by simp [navStep]

/-- Exact Euclidean step length $\mathrm{dist}(\mathrm{navStep}(\alpha, \mu_{\mathrm{prev}},
\mu_{\mathrm{target}}), \mu_{\mathrm{prev}}) = |\alpha|$ when
$\mu_{\mathrm{target}} \ne \mu_{\mathrm{prev}}$. -/
theorem dist_navStep_self_of_ne {D : ℕ} (α : ℝ) {μPrev μTarget : EuclideanSpace ℝ (Fin D)}
    (hne : μTarget ≠ μPrev) :
    dist (navStep α μPrev μTarget) μPrev = |α| := by
  rw [navStep_apply, dist_self_add_left, norm_smul, norm_unitStepDir_eq_one hne, mul_one,
    Real.norm_eq_abs]

/-- Unconditional step-length bound $\mathrm{dist}(\mathrm{navStep}(\alpha, \mu_{\mathrm{prev}},
\mu_{\mathrm{target}}), \mu_{\mathrm{prev}}) \le |\alpha|$. -/
theorem dist_navStep_self_le {D : ℕ} (α : ℝ) (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    dist (navStep α μPrev μTarget) μPrev ≤ |α| := by
  by_cases h : μTarget = μPrev
  · subst h; simp
  · exact (dist_navStep_self_of_ne α h).le

/-- Affine-combination representation of `navStep` along the segment from `μPrev` to `μTarget`
when $\mu_{\mathrm{target}} \ne \mu_{\mathrm{prev}}$. -/
theorem navStep_eq_affine_comb {D : ℕ} (α : ℝ) {μPrev μTarget : EuclideanSpace ℝ (Fin D)}
    (hne : μTarget ≠ μPrev) :
    navStep α μPrev μTarget =
      (1 - α / dist μTarget μPrev) • μPrev + (α / dist μTarget μPrev) • μTarget := by
  rw [navStep_apply, unitStepDir_of_ne hne, dist_eq_norm, div_eq_mul_inv, smul_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Box invariance of `navStep`: whenever $\mu_{\mathrm{prev}}, \mu_{\mathrm{target}} \in
\mathrm{paramBox}(\mu_{\min}, \mu_{\max})$ and
$0 \le \alpha \le \mathrm{dist}(\mu_{\mathrm{target}}, \mu_{\mathrm{prev}})$, the updated point
stays inside `paramBox μMin μMax`. -/
theorem navStep_mem_paramBox {D : ℕ} {μMin μMax μPrev μTarget : EuclideanSpace ℝ (Fin D)}
    (hPrev : μPrev ∈ paramBox μMin μMax) (hTarget : μTarget ∈ paramBox μMin μMax)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ dist μTarget μPrev) :
    navStep α μPrev μTarget ∈ paramBox μMin μMax := by
  by_cases hne : μTarget = μPrev
  · subst hne; simpa using hTarget
  · rw [navStep_eq_affine_comb α hne]
    have hd_pos : 0 < dist μTarget μPrev := dist_pos.mpr hne
    exact convex_paramBox μMin μMax hPrev hTarget
      (sub_nonneg.mpr ((div_le_one hd_pos).mpr hα₁)) (div_nonneg hα₀ hd_pos.le) (by ring)

/-- Exact Euclidean distance reduction toward `μTarget`: whenever
$0 \le \alpha \le \mathrm{dist}(\mu_{\mathrm{target}}, \mu_{\mathrm{prev}})$, `navStep` reduces the
distance to `μTarget` by exactly $\alpha$. -/
theorem dist_navStep_target {D : ℕ} {μPrev μTarget : EuclideanSpace ℝ (Fin D)}
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ dist μTarget μPrev) :
    dist (navStep α μPrev μTarget) μTarget = dist μTarget μPrev - α := by
  by_cases hne : μTarget = μPrev
  · subst hne
    have hα_eq : α = 0 := le_antisymm (by simpa using hα₁) hα₀
    subst hα_eq; simp
  · have hd_pos : 0 < dist μTarget μPrev := dist_pos.mpr hne
    have ht₁ : 0 ≤ 1 - α / dist μTarget μPrev := sub_nonneg.mpr ((div_le_one hd_pos).mpr hα₁)
    have hsub : navStep α μPrev μTarget - μTarget =
        (1 - α / dist μTarget μPrev) • (μPrev - μTarget) := by
      rw [navStep_eq_affine_comb α hne]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁, ← dist_eq_norm,
      dist_comm μPrev μTarget]
    field_simp [hd_pos.ne']

/-- Iterated parameter-space navigation path starting at $\mu_0$ and stepping toward a sequence of
local maximizers `targets : ℕ → EuclideanSpace ℝ (Fin D)`. -/
def globalNavPath {D : ℕ} (α : ℝ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (targets : ℕ → EuclideanSpace ℝ (Fin D)) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => μ₀
  | k + 1 => navStep α (globalNavPath α μ₀ targets k) (targets k)

@[simp, grind =]
lemma globalNavPath_zero {D : ℕ} (α : ℝ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (targets : ℕ → EuclideanSpace ℝ (Fin D)) :
    globalNavPath α μ₀ targets 0 = μ₀ := rfl

@[simp, grind =]
lemma globalNavPath_succ {D : ℕ} (α : ℝ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (targets : ℕ → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    globalNavPath α μ₀ targets (k + 1) =
      navStep α (globalNavPath α μ₀ targets k) (targets k) := rfl

/-- Cumulative excursion bound $\mathrm{dist}(\mu_k, \mu_0) \le k |\alpha|$ for `globalNavPath`. -/
theorem dist_globalNavPath_start_le {D : ℕ} (α : ℝ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (targets : ℕ → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    dist (globalNavPath α μ₀ targets k) μ₀ ≤ (k : ℝ) * |α| := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [globalNavPath_succ, Nat.cast_add, Nat.cast_one]
    linarith [dist_triangle (navStep α (globalNavPath α μ₀ targets n) (targets n))
      (globalNavPath α μ₀ targets n) μ₀,
      dist_navStep_self_le α (globalNavPath α μ₀ targets n) (targets n),
      show |α| + (n : ℝ) * |α| = ((n : ℝ) + 1) * |α| by ring]

/-- Exact multi-step linear distance contraction along `globalNavPath` whenever steps $0, \dots,
k - 1$ target a common point `μStar` and $k \alpha \le \mathrm{dist}(\mu^*, \mu_0)$
($0 \le \alpha$). -/
theorem dist_globalNavPath_const_target {D : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (μ₀ μStar : EuclideanSpace ℝ (Fin D)) {targets : ℕ → EuclideanSpace ℝ (Fin D)}
    {k : ℕ} (htargets : ∀ j < k, targets j = μStar)
    (hbudget : (k : ℝ) * α ≤ dist μStar μ₀) :
    dist (globalNavPath α μ₀ targets k) μStar = dist μStar μ₀ - (k : ℝ) * α := by
  induction k with
  | zero => simp [dist_comm]
  | succ n ih =>
    have hn_budget : (n : ℝ) * α ≤ dist μStar μ₀ := by
      push_cast at hbudget; linarith
    have hprev := ih (fun j hj ↦ htargets j (Nat.lt_succ_of_lt hj)) hn_budget
    have hstep_le : α ≤ dist μStar (globalNavPath α μ₀ targets n) := by
      rw [dist_comm, hprev]; push_cast at hbudget; linarith
    rw [globalNavPath_succ, htargets n (Nat.lt_succ_self n), dist_navStep_target hα hstep_le,
      dist_comm μStar, hprev]
    push_cast; ring

/-- Printed unshifted Global Sampling formula $\alpha \hat{\mu}$, omitting the current-point
translation $\mu_{\mathrm{prev}} + \cdot$. -/
def printedGlobalStep {D : ℕ} (α : ℝ) (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  α • unitStepDir μPrev μTarget

@[simp, grind =]
lemma printedGlobalStep_apply {D : ℕ} (α : ℝ) (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    printedGlobalStep α μPrev μTarget = α • unitStepDir μPrev μTarget := rfl

/-- For every pair $(\mu_{\mathrm{prev}}, \mu_{\mathrm{target}})$, `printedGlobalStep` lies in the
origin-centered closed ball $\overline{B}(0, |\alpha|)$. -/
theorem norm_printedGlobalStep_le {D : ℕ} (α : ℝ) (μPrev μTarget : EuclideanSpace ℝ (Fin D)) :
    ‖printedGlobalStep α μPrev μTarget‖ ≤ |α| := by
  rw [printedGlobalStep_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg α) (norm_unitStepDir_le_one μPrev μTarget)

/-- Concrete Lorenz counterexample to `printedGlobalStep`: from `lorenzPrelimStart = (153, 45)`
toward `lorenzPrelimOpt = (300, 4)` with step size $\alpha = 0.1$, `printedGlobalStep` lands inside
$\overline{B}(0, 0.1)$ and strictly outside `lorenzPrelimDomain = [80, 300] × [4, 50]`. -/
theorem printedGlobalStep_not_mem_lorenzPrelimDomain :
    printedGlobalStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) lorenzPrelimStepSize ∧
      printedGlobalStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt ∉
        lorenzPrelimDomain := by
  have hnorm : ‖printedGlobalStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt‖ ≤
      lorenzPrelimStepSize := by
    simpa [lorenzPrelimStepSize_eq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using
      norm_printedGlobalStep_le lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt
  refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, fun hmem ↦ ?_⟩
  have h0 := PiLp.norm_apply_le
    (printedGlobalStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt) 0
  rw [Real.norm_eq_abs] at h0
  have hlow : (80 : ℝ) ≤
      printedGlobalStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt 0 := (hmem 0).1
  have hhigh : printedGlobalStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt 0 ≤
      1 / 10 := by
    simpa [lorenzPrelimStepSize_eq] using (le_abs_self _).trans (h0.trans hnorm)
  linarith

/-- By contrast, the additive navigation step `navStep` from `lorenzPrelimStart = (153, 45)` toward
`lorenzPrelimOpt = (300, 4)` with step size $\alpha = 0.1$ remains inside `lorenzPrelimDomain` and
strictly decreases Euclidean distance to `lorenzPrelimOpt` by $0.1$. -/
theorem navStep_lorenzPrelimStart_mem_domain :
    navStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt ∈ lorenzPrelimDomain ∧
      dist (navStep lorenzPrelimStepSize lorenzPrelimStart lorenzPrelimOpt) lorenzPrelimOpt =
        dist lorenzPrelimOpt lorenzPrelimStart - lorenzPrelimStepSize := by
  have hdist_gt : lorenzPrelimStepSize ≤ dist lorenzPrelimOpt lorenzPrelimStart := by
    rw [dist_comm, lorenzPrelimStepSize_eq]
    linarith [dist_lorenzPrelimStart_opt_bounds.1]
  have hα_nn : 0 ≤ lorenzPrelimStepSize := by simp [lorenzPrelimStepSize_eq]
  exact ⟨navStep_mem_paramBox lorenzPrelimStart_mem_domain lorenzPrelimOpt_mem_domain
    hα_nn hdist_gt, dist_navStep_target hα_nn hdist_gt⟩

end GlobalSampling

/-! ### 3. Local Sampling Trust-Region Scheme and Confidence Factor -/

section LocalSampling

/-- Printed Local Sampling interval product
$\{\mu \in \mathbb{R}^D \mid \forall i,\, (1 - \gamma)(\mu_{\mathrm{prev}, i} - \mu_{\min, i}) \le
\mu_i \le (1 - \gamma)(\mu_{\max, i} - \mu_{\mathrm{prev}, i})\}$. -/
def printedLocalSearchBox {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {μ | ∀ i, (1 - γ) * (μPrev i - μMin i) ≤ μ i ∧ μ i ≤ (1 - γ) * (μMax i - μPrev i)}

@[simp, grind =]
lemma mem_printedLocalSearchBox_iff {D : ℕ} {μMin μMax μPrev μ : EuclideanSpace ℝ (Fin D)}
    {γ : ℝ} :
    μ ∈ printedLocalSearchBox μMin μMax μPrev γ ↔
      ∀ i, (1 - γ) * (μPrev i - μMin i) ≤ μ i ∧ μ i ≤ (1 - γ) * (μMax i - μPrev i) := Iff.rfl

/-- At $\gamma = 1$, `printedLocalSearchBox` collapses to $\{0\}$ regardless of `μPrev`. -/
@[simp]
theorem printedLocalSearchBox_one {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) :
    printedLocalSearchBox μMin μMax μPrev 1 = {0} := by
  ext μ
  simp only [mem_printedLocalSearchBox_iff, sub_self, zero_mul, Set.mem_singleton_iff]
  exact ⟨fun h ↦ PiLp.ext fun i ↦ le_antisymm (h i).2 (h i).1, fun h i ↦ h ▸ by simp⟩

/-- Concrete Lorenz counterexample to `printedLocalSearchBox`: at `lorenzPrelimStart = (153, 45)`
in `lorenzPrelimDomain = [80, 300] × [4, 50]`, for every $\gamma < 1$ (in particular every
$\gamma \in [0, 1)$), the printed search region is empty because $(1 - \gamma) \cdot 41 >
(1 - \gamma) \cdot 5$ on the $\sigma$ coordinate. -/
theorem printedLocalSearchBox_lorenzStart_eq_empty {γ : ℝ} (hγ : γ < 1) :
    printedLocalSearchBox lorenzPrelimMin lorenzPrelimMax lorenzPrelimStart γ = ∅ := by
  ext μ
  simp only [mem_printedLocalSearchBox_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 := h 1
  simp only [lorenzPrelimStart, lorenzPrelimMin, lorenzPrelimMax, Matrix.cons_val_one,
    Matrix.cons_val_zero, PiLp.toLp_apply] at h1
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ
  linarith [h1.1, h1.2]

/-- Over the entire confidence range $\gamma \in [0, 1]$, `printedLocalSearchBox` at
`lorenzPrelimStart = (153, 45)` is disjoint from `lorenzPrelimDomain = [80, 300] × [4, 50]` and
never contains `lorenzPrelimStart`. -/
theorem printedLocalSearchBox_lorenzStart_disjoint_domain {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    printedLocalSearchBox lorenzPrelimMin lorenzPrelimMax lorenzPrelimStart γ ∩
        lorenzPrelimDomain = ∅ ∧
      lorenzPrelimStart ∉
        printedLocalSearchBox lorenzPrelimMin lorenzPrelimMax lorenzPrelimStart γ := by
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · rw [printedLocalSearchBox_one]
    have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ lorenzPrelimDomain := by
      intro h0
      have hlo := (h0 0).1
      simp [lorenzPrelimMin] at hlo
      norm_num at hlo
    refine ⟨Set.singleton_inter_eq_empty.mpr h0_not, fun hmem ↦ ?_⟩
    have hstart0 : lorenzPrelimStart 0 = 0 := congrArg (fun v ↦ v 0) hmem
    simp [lorenzPrelimStart] at hstart0
  · rw [printedLocalSearchBox_lorenzStart_eq_empty hlt]
    simp

/-- Lower corner of the centered Local Sampling rectangular trust region:
$\gamma \mu_{\mathrm{prev}, i} + (1 - \gamma) \mu_{\min, i} =
\mu_{\mathrm{prev}, i} - (1 - \gamma)(\mu_{\mathrm{prev}, i} - \mu_{\min, i})$. -/
def localTrustMin {D : ℕ} (μMin μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  toLp 2 fun i ↦ γ * μPrev i + (1 - γ) * μMin i

@[simp, grind =]
lemma localTrustMin_apply {D : ℕ} (μMin μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) (i : Fin D) :
    localTrustMin μMin μPrev γ i = γ * μPrev i + (1 - γ) * μMin i := rfl

lemma localTrustMin_eq_sub {D : ℕ} (μMin μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) (i : Fin D) :
    localTrustMin μMin μPrev γ i = μPrev i - (1 - γ) * (μPrev i - μMin i) := by
  simp only [localTrustMin_apply]; ring

/-- Upper corner of the centered Local Sampling rectangular trust region:
$\gamma \mu_{\mathrm{prev}, i} + (1 - \gamma) \mu_{\max, i} =
\mu_{\mathrm{prev}, i} + (1 - \gamma)(\mu_{\max, i} - \mu_{\mathrm{prev}, i})$. -/
def localTrustMax {D : ℕ} (μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  toLp 2 fun i ↦ γ * μPrev i + (1 - γ) * μMax i

@[simp, grind =]
lemma localTrustMax_apply {D : ℕ} (μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) (i : Fin D) :
    localTrustMax μMax μPrev γ i = γ * μPrev i + (1 - γ) * μMax i := rfl

lemma localTrustMax_eq_add {D : ℕ} (μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) (i : Fin D) :
    localTrustMax μMax μPrev γ i = μPrev i + (1 - γ) * (μMax i - μPrev i) := by
  simp only [localTrustMax_apply]; ring

/-- Centered Local Sampling rectangular trust region around `μPrev` with confidence factor
$\gamma \in [0, 1]$:
$\{\mu \in \mathbb{R}^D \mid \forall i,\, \gamma \mu_{\mathrm{prev}, i} + (1 - \gamma) \mu_{\min, i}
\le \mu_i \le \gamma \mu_{\mathrm{prev}, i} + (1 - \gamma) \mu_{\max, i}\}$. -/
def localTrustBox {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  paramBox (localTrustMin μMin μPrev γ) (localTrustMax μMax μPrev γ)

lemma localTrustBox_def {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    localTrustBox μMin μMax μPrev γ =
      paramBox (localTrustMin μMin μPrev γ) (localTrustMax μMax μPrev γ) := rfl

@[simp, grind =]
lemma mem_localTrustBox_iff {D : ℕ} {μMin μMax μPrev μ : EuclideanSpace ℝ (Fin D)} {γ : ℝ} :
    μ ∈ localTrustBox μMin μMax μPrev γ ↔
      ∀ i, γ * μPrev i + (1 - γ) * μMin i ≤ μ i ∧
        μ i ≤ γ * μPrev i + (1 - γ) * μMax i := Iff.rfl

/-- Closedness of `localTrustBox`. -/
theorem isClosed_localTrustBox {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    IsClosed (localTrustBox μMin μMax μPrev γ) := isClosed_paramBox _ _

/-- Compactness of `localTrustBox`. -/
theorem isCompact_localTrustBox {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    IsCompact (localTrustBox μMin μMax μPrev γ) := isCompact_paramBox _ _

/-- Convexity of `localTrustBox`. -/
theorem convex_localTrustBox {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    Convex ℝ (localTrustBox μMin μMax μPrev γ) := convex_paramBox _ _

/-- For $\mu_{\mathrm{prev}} \in \mathrm{paramBox}(\mu_{\min}, \mu_{\max})$ and $\gamma \le 1$, the
current iterate $\mu_{\mathrm{prev}}$ belongs to `localTrustBox μMin μMax μPrev γ`. -/
theorem mem_localTrustBox_self {D : ℕ} {μMin μMax μPrev : EuclideanSpace ℝ (Fin D)}
    (hPrev : μPrev ∈ paramBox μMin μMax) {γ : ℝ} (hγ : γ ≤ 1) :
    μPrev ∈ localTrustBox μMin μMax μPrev γ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ
  intro i
  simp only [localTrustMin_apply, localTrustMax_apply]
  obtain ⟨hlo, hhi⟩ := hPrev i
  exact ⟨by linarith [mul_nonneg h1γ (sub_nonneg.mpr hlo)],
    by linarith [mul_nonneg h1γ (sub_nonneg.mpr hhi)]⟩

/-- For $\mu_{\mathrm{prev}} \in \mathrm{paramBox}(\mu_{\min}, \mu_{\max})$ and $\gamma \in [0, 1]$,
`localTrustBox μMin μMax μPrev γ` is contained in the global box `paramBox μMin μMax`. -/
theorem localTrustBox_subset_paramBox {D : ℕ} {μMin μMax μPrev : EuclideanSpace ℝ (Fin D)}
    (hPrev : μPrev ∈ paramBox μMin μMax) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    localTrustBox μMin μMax μPrev γ ⊆ paramBox μMin μMax := by
  refine paramBox_mono (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [localTrustMin_apply]
    linarith [mul_nonneg hγ.1 (sub_nonneg.mpr (hPrev i).1)]
  · simp only [localTrustMax_apply]
    linarith [mul_nonneg hγ.1 (sub_nonneg.mpr (hPrev i).2)]

/-- At zero confidence ($\gamma = 0$), `localTrustBox` expands to `paramBox μMin μMax`. -/
@[simp, grind =]
theorem localTrustBox_zero {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) :
    localTrustBox μMin μMax μPrev 0 = paramBox μMin μMax := by
  have hmin : localTrustMin μMin μPrev 0 = μMin := by ext i; simp
  have hmax : localTrustMax μMax μPrev 0 = μMax := by ext i; simp
  rw [localTrustBox_def, hmin, hmax]

/-- At full confidence ($\gamma = 1$), `localTrustBox` collapses to $\{\mu_{\mathrm{prev}}\}$. -/
@[simp, grind =]
theorem localTrustBox_one {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) :
    localTrustBox μMin μMax μPrev 1 = {μPrev} := by
  have hmin : localTrustMin μMin μPrev 1 = μPrev := by ext i; simp
  have hmax : localTrustMax μMax μPrev 1 = μPrev := by ext i; simp
  rw [localTrustBox_def, hmin, hmax, paramBox_self]

/-- Antitonicity of `localTrustBox` with respect to $\gamma$: for
$\mu_{\mathrm{prev}} \in \mathrm{paramBox}(\mu_{\min}, \mu_{\max})$ and $\gamma_1 \le \gamma_2$,
`localTrustBox ... γ₂ ⊆ localTrustBox ... γ₁`. -/
theorem localTrustBox_antitone {D : ℕ} {μMin μMax μPrev : EuclideanSpace ℝ (Fin D)}
    (hPrev : μPrev ∈ paramBox μMin μMax) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    localTrustBox μMin μMax μPrev γ₂ ⊆ localTrustBox μMin μMax μPrev γ₁ := by
  have hd : 0 ≤ γ₂ - γ₁ := sub_nonneg.mpr hγ
  refine paramBox_mono (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [localTrustMin_apply]
    linarith [mul_nonneg hd (sub_nonneg.mpr (hPrev i).1)]
  · simp only [localTrustMax_apply]
    linarith [mul_nonneg hd (sub_nonneg.mpr (hPrev i).2)]

/-- Coordinate width of `localTrustBox` equals $(1 - \gamma)(\mu_{\max, i} - \mu_{\min, i})$ and
tends to $0$ as $\gamma \to 1$. -/
theorem localTrustMax_sub_min {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D)) (γ : ℝ)
    (i : Fin D) :
    localTrustMax μMax μPrev γ i - localTrustMin μMin μPrev γ i =
      (1 - γ) * (μMax i - μMin i) := by
  simp only [localTrustMax_apply, localTrustMin_apply]; ring

theorem tendsto_localTrustWidth_nhds_one {D : ℕ} (μMin μMax μPrev : EuclideanSpace ℝ (Fin D))
    (i : Fin D) :
    Tendsto (fun γ : ℝ ↦ localTrustMax μMax μPrev γ i - localTrustMin μMin μPrev γ i)
      (𝓝 1) (𝓝 0) := by
  simp_rw [localTrustMax_sub_min]
  have hcont : Continuous (fun γ : ℝ ↦ (1 - γ) * (μMax i - μMin i)) := by fun_prop
  simpa using hcont.tendsto 1

/-- Linear Euclidean diameter contraction of `localTrustBox`: for $\gamma \le 1$ and any
$x, y \in \mathrm{localTrustBox}(\mu_{\min}, \mu_{\max}, \mu_{\mathrm{prev}}, \gamma)$,
$\mathrm{dist}(x, y) \le (1 - \gamma)\, \mathrm{dist}(\mu_{\min}, \mu_{\max})$. -/
theorem dist_le_of_mem_localTrustBox {D : ℕ} {μMin μMax μPrev x y : EuclideanSpace ℝ (Fin D)}
    {γ : ℝ} (hγ : γ ≤ 1) (hx : x ∈ localTrustBox μMin μMax μPrev γ)
    (hy : y ∈ localTrustBox μMin μMax μPrev γ) :
    dist x y ≤ (1 - γ) * dist μMin μMax := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · rw [localTrustBox_one] at hx hy
    subst hx hy
    simp
  · have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hlt).le
    have hsq : dist x y ^ 2 ≤ ((1 - γ) * dist μMin μMax) ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, mul_pow, dist_eq_norm, PiLp.norm_sq_eq_of_L2,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hx₁, hx₂⟩ := hx i
      obtain ⟨hy₁, hy₂⟩ := hy i
      simp only [localTrustMin_apply, localTrustMax_apply] at hx₁ hx₂ hy₁ hy₂
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have habs : |x i - y i| ≤ (1 - γ) * (μMax i - μMin i) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        (x i - y i) ^ 2 = |x i - y i| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 - γ) * (μMax i - μMin i)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (1 - γ) ^ 2 * (μMin i - μMax i) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg h1γ dist_nonneg) (by simpa only [sq] using hsq)

/-- Existence of a maximizer inside `localTrustBox` for any objective $f$ continuous on
`localTrustBox μMin μMax μPrev γ` ($\mu_{\mathrm{prev}} \in \mathrm{paramBox}(\mu_{\min},
\mu_{\max})$, $\gamma \le 1$). -/
theorem exists_isMaxOn_localTrustBox {D : ℕ} {μMin μMax μPrev : EuclideanSpace ℝ (Fin D)}
    (hPrev : μPrev ∈ paramBox μMin μMax) {γ : ℝ} (hγ : γ ≤ 1)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContinuousOn f (localTrustBox μMin μMax μPrev γ)) :
    ∃ μStar ∈ localTrustBox μMin μMax μPrev γ,
      IsMaxOn f (localTrustBox μMin μMax μPrev γ) μStar :=
  (isCompact_localTrustBox μMin μMax μPrev γ).exists_isMaxOn
    ⟨μPrev, mem_localTrustBox_self hPrev hγ⟩ hf

end LocalSampling

/-! ### 4. Window Standard Deviation Bounds and Directional Confidence Factor -/

section WindowConfidence

/-- Empirical mean $\frac{1}{p} \sum_{r=0}^{p-1} v_r$ of a finite scalar window
$v : \mathrm{Fin}\,p \to \mathbb{R}$. -/
def scalarMean {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  (∑ r, v r) / (p : ℝ)

@[simp, grind =]
lemma scalarMean_apply {p : ℕ} (v : Fin p → ℝ) :
    scalarMean v = (∑ r, v r) / (p : ℝ) := rfl

/-- Population variance $\frac{1}{p} \sum_{r=0}^{p-1} (v_r - \bar{v})^2$ of a finite scalar window
$v : \mathrm{Fin}\,p \to \mathbb{R}$. -/
def scalarVar {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  (∑ r, (v r - scalarMean v) ^ 2) / (p : ℝ)

@[simp, grind =]
lemma scalarVar_apply {p : ℕ} (v : Fin p → ℝ) :
    scalarVar v = (∑ r, (v r - scalarMean v) ^ 2) / (p : ℝ) := rfl

/-- Population standard deviation $\sqrt{\mathrm{scalarVar}(v)}$ of a finite scalar window
$v : \mathrm{Fin}\,p \to \mathbb{R}$. -/
def scalarStd {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (scalarVar v)

@[simp, grind =]
lemma scalarStd_apply {p : ℕ} (v : Fin p → ℝ) :
    scalarStd v = Real.sqrt (scalarVar v) := rfl

/-- Componentwise empirical mean of a window $u : \mathrm{Fin}\,p \to \mathbb{R}^D$ of $p$
direction vectors. -/
def windowCoordMean {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) : ℝ :=
  (∑ r, u r i) / (p : ℝ)

@[simp, grind =]
lemma windowCoordMean_apply {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    windowCoordMean u i = (∑ r, u r i) / (p : ℝ) := rfl

/-- Componentwise population variance of a window $u : \mathrm{Fin}\,p \to \mathbb{R}^D$ of $p$
direction vectors. -/
def windowCoordVar {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) : ℝ :=
  (∑ r, (u r i - windowCoordMean u i) ^ 2) / (p : ℝ)

@[simp, grind =]
lemma windowCoordVar_apply {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    windowCoordVar u i = (∑ r, (u r i - windowCoordMean u i) ^ 2) / (p : ℝ) := rfl

/-- Componentwise population standard deviation $\sigma_i^{(p)}$ of a window
$u : \mathrm{Fin}\,p \to \mathbb{R}^D$ of $p$ direction vectors. -/
def windowCoordStd {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) : ℝ :=
  Real.sqrt (windowCoordVar u i)

@[simp, grind =]
lemma windowCoordStd_apply {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    windowCoordStd u i = Real.sqrt (windowCoordVar u i) := rfl

/-- Directional confidence factor $\gamma = 1 - \prod_{i=1}^D \sigma_i^{(p)}$ computed from the
componentwise standard deviations of a $p$-step direction window. -/
def directionConfidence {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) : ℝ :=
  1 - ∏ i : Fin D, windowCoordStd u i

@[simp, grind =]
lemma directionConfidence_apply {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) :
    directionConfidence u = 1 - ∏ i : Fin D, windowCoordStd u i := rfl

/-- Nonnegativity of `scalarVar`, `scalarStd`, `windowCoordVar`, and `windowCoordStd`. -/
theorem scalarVar_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ scalarVar v :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg p)

theorem scalarStd_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ scalarStd v :=
  Real.sqrt_nonneg _

theorem windowCoordVar_nonneg {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    0 ≤ windowCoordVar u i := scalarVar_nonneg _

theorem windowCoordStd_nonneg {D p : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    0 ≤ windowCoordStd u i := scalarStd_nonneg _

/-- Second-moment decomposition $\mathrm{Var}(v) = \frac{1}{p} \sum_r v_r^2 - \bar{v}^2$ for
$0 < p$. -/
theorem scalarVar_eq_mean_sq_sub_sq_mean {p : ℕ} (hp : 0 < p) (v : Fin p → ℝ) :
    scalarVar v = (∑ r, v r ^ 2) / (p : ℝ) - scalarMean v ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsum_v : ∑ r, v r = (p : ℝ) * scalarMean v := by
    rw [scalarMean_apply, mul_div_cancel₀ _ hp_ne]
  have hexpand : ∑ r, (v r - scalarMean v) ^ 2 =
      (∑ r, v r ^ 2) - 2 * scalarMean v * (∑ r, v r) + (p : ℝ) * scalarMean v ^ 2 := by
    have hterm : ∀ r : Fin p, (v r - scalarMean v) ^ 2 =
        (v r ^ 2 - 2 * scalarMean v * v r) + scalarMean v ^ 2 := fun r ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [scalarVar_apply, hexpand, hsum_v]
  field_simp [hp_ne]
  ring

/-- Componentwise second-moment variance decomposition for direction windows ($0 < p$). -/
theorem windowCoordVar_eq_mean_sq_sub_sq_mean {D p : ℕ} (hp : 0 < p)
    (u : Fin p → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    windowCoordVar u i = (∑ r, (u r i) ^ 2) / (p : ℝ) - (windowCoordMean u i) ^ 2 :=
  scalarVar_eq_mean_sq_sub_sq_mean hp (fun r ↦ u r i)

/-- Variance and standard deviation of any constant window vanish. -/
theorem scalarVar_const {p : ℕ} (c : ℝ) : scalarVar (fun _ : Fin p ↦ c) = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [scalarVar]
  · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hmean : scalarMean (fun _ : Fin p ↦ c) = c := by
      simp [scalarMean, mul_div_cancel_left₀ c hp_ne]
    rw [scalarVar_apply, hmean]
    simp

theorem scalarStd_const {p : ℕ} (c : ℝ) : scalarStd (fun _ : Fin p ↦ c) = 0 := by
  rw [scalarStd_apply, scalarVar_const, Real.sqrt_zero]

theorem windowCoordStd_const {D p : ℕ} (μ : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    windowCoordStd (fun _ : Fin p ↦ μ) i = 0 :=
  scalarStd_const (μ i)

/-- Sharp upper bound $\mathrm{Var}(v) \le 1$ and $\mathrm{scalarStd}(v) \le 1$ for any scalar
window $v : \mathrm{Fin}\,p \to [-1, 1]$. -/
theorem scalarVar_le_one {p : ℕ} {v : Fin p → ℝ} (hv : ∀ r, |v r| ≤ 1) :
    scalarVar v ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [scalarVar]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [scalarVar_eq_mean_sq_sub_sq_mean hp]
    have hsum_le : ∑ r, v r ^ 2 ≤ (p : ℝ) := by
      calc
        ∑ r, v r ^ 2 ≤ ∑ _r : Fin p, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hv r)
        _ = (p : ℝ) := by simp
    linarith [(div_le_one hp_pos).mpr hsum_le, sq_nonneg (scalarMean v)]

theorem scalarStd_le_one {p : ℕ} {v : Fin p → ℝ} (hv : ∀ r, |v r| ≤ 1) :
    scalarStd v ≤ 1 :=
  Real.sqrt_le_one.mpr (scalarVar_le_one hv)

/-- Every direction vector window $u : \mathrm{Fin}\,p \to \mathbb{R}^D$ with
$\forall r,\, \|u_r\| \le 1$ (including every `unitStepDir` output) has componentwise variance
$\le 1$ and standard deviation $\sigma_i^{(p)} \le 1$. -/
theorem windowCoordVar_le_one {D p : ℕ} {u : Fin p → EuclideanSpace ℝ (Fin D)}
    (hu : ∀ r, ‖u r‖ ≤ 1) (i : Fin D) :
    windowCoordVar u i ≤ 1 :=
  scalarVar_le_one fun r ↦ by
    have h := PiLp.norm_apply_le (u r) i
    rw [Real.norm_eq_abs] at h
    exact h.trans (hu r)

theorem windowCoordStd_le_one {D p : ℕ} {u : Fin p → EuclideanSpace ℝ (Fin D)}
    (hu : ∀ r, ‖u r‖ ≤ 1) (i : Fin D) :
    windowCoordStd u i ≤ 1 :=
  Real.sqrt_le_one.mpr (windowCoordVar_le_one hu i)

/-- Helper characterization of $\mathrm{scalarStd}(v) = 1$ for $0 < p$ and $|v_r| \le 1$:
attained iff every entry lies in $\{-1, 1\}$ and $\sum_r v_r = 0$. -/
private lemma scalarStd_eq_one_iff_pm_one_and_sum_zero {p : ℕ} (hp : 0 < p) {v : Fin p → ℝ}
    (hv : ∀ r, |v r| ≤ 1) :
    scalarStd v = 1 ↔ (∀ r, v r = -1 ∨ v r = 1) ∧ ∑ r, v r = 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  rw [scalarStd_apply, Real.sqrt_eq_one, scalarVar_eq_mean_sq_sub_sq_mean hp]
  constructor
  · intro hvar
    have hsq_le : ∀ r, v r ^ 2 ≤ 1 := fun r ↦ by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hv r)
    have hsum_le : ∑ r, v r ^ 2 ≤ (p : ℝ) := by
      calc
        ∑ r, v r ^ 2 ≤ ∑ _r : Fin p, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hsq_le r
        _ = (p : ℝ) := by simp
    have hdiv_le : (∑ r, v r ^ 2) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hsum_le
    have hmean_zero : scalarMean v = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (scalarMean v)])
    rw [hmean_zero, zero_pow two_ne_zero, sub_zero] at hvar
    have hsum_eq : ∑ r, v r ^ 2 = (p : ℝ) := (div_eq_one_iff_eq hp_ne).mp hvar
    have hdiff_zero : ∑ r : Fin p, (1 - v r ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]; simp [hsum_eq]
    have hall_sq : ∀ r, v r ^ 2 = 1 := fun r ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hsq_le j)).mp
        hdiff_zero r (Finset.mem_univ r)
      linarith
    have hsum_zero : ∑ r, v r = 0 := by
      rw [scalarMean_apply, div_eq_zero_iff] at hmean_zero
      exact hmean_zero.resolve_right hp_ne
    exact ⟨fun r ↦ (sq_eq_one_iff.mp (hall_sq r)).symm, hsum_zero⟩
  · rintro ⟨hpm, hsum⟩
    have hmean : scalarMean v = 0 := by simp [scalarMean, hsum]
    have hsq : ∀ r, v r ^ 2 = 1 := fun r ↦ sq_eq_one_iff.mpr (hpm r).symm
    rw [hmean]
    simp [hsq, div_self hp_ne]

/-- Partitioning `Finset.univ` into $-1$ and $+1$ fibers for any binary sequence
$v : \mathrm{Fin}\,p \to \{-1, 1\}$. -/
private lemma pm_one_filter_card_and_sum {p : ℕ} {v : Fin p → ℝ}
    (hpm : ∀ r, v r = -1 ∨ v r = 1) :
    (Finset.univ.filter fun r ↦ v r = -1).card +
        (Finset.univ.filter fun r ↦ v r = 1).card = p ∧
      ∑ r, v r =
        ((Finset.univ.filter fun r ↦ v r = 1).card : ℝ) -
          ((Finset.univ.filter fun r ↦ v r = -1).card : ℝ) := by
  set S_neg := Finset.univ.filter fun r ↦ v r = -1
  set S_pos := Finset.univ.filter fun r ↦ v r = 1
  have hdisj : Disjoint S_neg S_pos := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; linarith
  have hunion : S_neg ∪ S_pos = Finset.univ := by
    ext r
    simp only [S_neg, S_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact hpm r
  have hcard : S_neg.card + S_pos.card = p := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ r, v r = (S_pos.card : ℝ) - (S_neg.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hsum_neg : ∑ r ∈ S_neg, v r = -(S_neg.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun r hr ↦ (Finset.mem_filter.mp hr).2 :
        ∀ r ∈ S_neg, v r = (-1 : ℝ)), Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum_pos : ∑ r ∈ S_pos, v r = (S_pos.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun r hr ↦ (Finset.mem_filter.mp hr).2 :
        ∀ r ∈ S_pos, v r = (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  exact ⟨hcard, hsum⟩

/-- Exact $50\%$-at-$-1$ and $50\%$-at-$+1$ attainment theorem: for an even window size $p = 2m$
($0 < m$) and any bounded sequence $v : \mathrm{Fin}\,(2m) \to [-1, 1]$, the standard deviation
equals $1$ if and only if exactly $m$ entries equal $-1$ and $m$ entries equal $+1$. -/
theorem scalarStd_eq_one_iff_half_split {m : ℕ} (hm : 0 < m) {v : Fin (2 * m) → ℝ}
    (hv : ∀ r, |v r| ≤ 1) :
    scalarStd v = 1 ↔
      (Finset.univ.filter fun r ↦ v r = -1).card = m ∧
        (Finset.univ.filter fun r ↦ v r = 1).card = m := by
  have hp : 0 < 2 * m := Nat.mul_pos (by decide) hm
  rw [scalarStd_eq_one_iff_pm_one_and_sum_zero hp hv]
  constructor
  · rintro ⟨hpm, hsum⟩
    obtain ⟨hcard, hsum_eq⟩ := pm_one_filter_card_and_sum hpm
    set c_neg := (Finset.univ.filter fun r ↦ v r = -1).card
    set c_pos := (Finset.univ.filter fun r ↦ v r = 1).card
    have hnat : c_pos = c_neg := Nat.cast_injective (R := ℝ) (by linarith)
    omega
  · rintro ⟨hc_neg, hc_pos⟩
    set S_neg := Finset.univ.filter fun r ↦ v r = -1
    set S_pos := Finset.univ.filter fun r ↦ v r = 1
    have hdisj : Disjoint S_neg S_pos := by
      rw [Finset.disjoint_filter]; intro r _ h1 h2; linarith
    have hunion_card : (S_neg ∪ S_pos).card = Fintype.card (Fin (2 * m)) := by
      rw [Finset.card_union_of_disjoint hdisj, hc_neg, hc_pos, Fintype.card_fin]; omega
    have hunion_eq : S_neg ∪ S_pos = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hunion_card])
    have hpm : ∀ r, v r = -1 ∨ v r = 1 := fun r ↦ by
      have hr : r ∈ S_neg ∪ S_pos := by rw [hunion_eq]; exact Finset.mem_univ r
      rcases Finset.mem_union.mp hr with h1 | h2
      · exact Or.inl (Finset.mem_filter.mp h1).2
      · exact Or.inr (Finset.mem_filter.mp h2).2
    obtain ⟨_, hsum_eq⟩ := pm_one_filter_card_and_sum hpm
    exact ⟨hpm, by rw [hsum_eq, hc_neg, hc_pos, sub_self]⟩

/-- Euclidean-window version of the $50\%$-at-$-1$ / $50\%$-at-$+1$ attainment theorem: for an even
window size $p = 2m$ ($0 < m$) and unit-bounded direction vectors $\forall r,\, \|u_r\| \le 1$,
coordinate $i$ has standard deviation $\sigma_i^{(2m)} = 1$ iff $m$ vectors have $u_{r, i} = -1$
and $m$ vectors have $u_{r, i} = 1$. -/
theorem windowCoordStd_eq_one_iff_half_split {D m : ℕ} (hm : 0 < m)
    {u : Fin (2 * m) → EuclideanSpace ℝ (Fin D)} (hu : ∀ r, ‖u r‖ ≤ 1) (i : Fin D) :
    windowCoordStd u i = 1 ↔
      (Finset.univ.filter fun r ↦ u r i = -1).card = m ∧
        (Finset.univ.filter fun r ↦ u r i = 1).card = m :=
  scalarStd_eq_one_iff_half_split hm fun r ↦ by
    have h := PiLp.norm_apply_le (u r) i
    rw [Real.norm_eq_abs] at h
    exact h.trans (hu r)

/-- Strict gap $\mathrm{scalarStd}(v) < 1$ for every odd window length $p = 2m + 1$ and every
bounded sequence $v : \mathrm{Fin}\,(2m + 1) \to [-1, 1]$. -/
theorem scalarStd_odd_lt_one {m : ℕ} {v : Fin (2 * m + 1) → ℝ} (hv : ∀ r, |v r| ≤ 1) :
    scalarStd v < 1 := by
  refine lt_of_le_of_ne (scalarStd_le_one hv) fun heq ↦ ?_
  obtain ⟨hpm, hsum⟩ :=
    (scalarStd_eq_one_iff_pm_one_and_sum_zero (by omega : 0 < 2 * m + 1) hv).mp heq
  obtain ⟨hcard, hsum_eq⟩ := pm_one_filter_card_and_sum hpm
  have hnat : (Finset.univ.filter fun r ↦ v r = 1).card =
      (Finset.univ.filter fun r ↦ v r = -1).card :=
    Nat.cast_injective (R := ℝ) (by linarith)
  rw [hnat] at hcard
  omega

/-- Algebraic simplification $\sqrt{24/25} = 2\sqrt{6}/5$ and strict inequality
$\sqrt{24/25} < 1$. -/
theorem sqrt_twenty_four_div_twenty_five_eq :
    Real.sqrt (24 / 25) = 2 * Real.sqrt 6 / 5 ∧ Real.sqrt (24 / 25) < 1 := by
  refine ⟨?_, ?_⟩
  · have h24 : (24 : ℝ) / 25 = (2 / 5) ^ 2 * 6 := by norm_num
    rw [h24, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    ring
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- For a five-step binary window $v : \mathrm{Fin}\,5 \to \{-1, 1\}$, the standard deviation is at
most $\sqrt{24/25} = 2\sqrt{6}/5 < 1$. -/
theorem scalarStd_five_pm_one_le {v : Fin 5 → ℝ} (hpm : ∀ r, v r = -1 ∨ v r = 1) :
    scalarStd v ≤ Real.sqrt (24 / 25) := by
  apply Real.sqrt_le_sqrt
  rw [scalarVar_eq_mean_sq_sub_sq_mean (by decide : 0 < 5)]
  have hsq : ∀ r, v r ^ 2 = 1 := fun r ↦ sq_eq_one_iff.mpr (hpm r).symm
  have hsum_sq : (∑ r, v r ^ 2) / (5 : ℝ) = 1 := by simp [hsq]
  obtain ⟨hcard, hsum⟩ := pm_one_filter_card_and_sum hpm
  set k : ℕ := (Finset.univ.filter fun r ↦ v r = 1).card
  have hk_le : k ≤ 5 := by omega
  have hneg_eq : (Finset.univ.filter fun r ↦ v r = -1).card = 5 - k := by omega
  have hsum_k : ∑ r, v r = 2 * (k : ℝ) - 5 := by
    rw [hsum, hneg_eq, Nat.cast_sub hk_le]; push_cast; ring
  have hsq_ge_one : 1 ≤ (∑ r, v r) ^ 2 := by
    rw [hsum_k]; interval_cases k <;> norm_num
  have hmean_sq : (1 : ℝ) / 25 ≤ scalarMean v ^ 2 := by
    rw [scalarMean_apply, div_pow]; norm_num; linarith
  linarith

/-- Exact attainment of the five-step binary maximum standard deviation $\sqrt{24/25}$ on
`![-1, -1, 1, 1, 1]`. -/
theorem scalarStd_five_pm_one_attained :
    (∀ r : Fin 5, (![-1, -1, 1, 1, 1] : Fin 5 → ℝ) r = -1 ∨
        (![-1, -1, 1, 1, 1] : Fin 5 → ℝ) r = 1) ∧
      scalarStd (![-1, -1, 1, 1, 1] : Fin 5 → ℝ) = Real.sqrt (24 / 25) := by
  refine ⟨fun r ↦ by fin_cases r <;> simp, ?_⟩
  rw [scalarStd_apply, scalarVar_eq_mean_sq_sub_sq_mean (by decide : 0 < 5)]
  congr 1
  simp [scalarMean, Fin.sum_univ_five]
  norm_num

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Whenever $\forall r,\, \|u_r\| \le 1$, the directional confidence factor
$\gamma = 1 - \prod_{i=1}^D \sigma_i^{(p)}$ belongs to $[0, 1]$. -/
theorem directionConfidence_mem_Icc {D p : ℕ} {u : Fin p → EuclideanSpace ℝ (Fin D)}
    (hu : ∀ r, ‖u r‖ ≤ 1) :
    directionConfidence u ∈ Set.Icc 0 1 := by
  have hnn : ∀ i : Fin D, 0 ≤ windowCoordStd u i := fun i ↦ windowCoordStd_nonneg u i
  have hle : ∀ i : Fin D, windowCoordStd u i ≤ 1 := fun i ↦ windowCoordStd_le_one hu i
  have hprod_nn : 0 ≤ ∏ i : Fin D, windowCoordStd u i := Finset.prod_nonneg fun i _ ↦ hnn i
  have hprod_le : ∏ i : Fin D, windowCoordStd u i ≤ 1 :=
    finset_prod_le_one Finset.univ (fun i _ ↦ hnn i) (fun i _ ↦ hle i)
  rw [directionConfidence_apply]
  exact ⟨sub_nonneg.mpr hprod_le, by linarith⟩

/-- For a constant direction history $u_r \equiv d$ in positive parameter dimension $0 < D$,
every coordinate standard deviation vanishes and `directionConfidence` equals $1$. -/
theorem directionConfidence_const_eq_one {D p : ℕ} (hD : 0 < D)
    (d : EuclideanSpace ℝ (Fin D)) :
    directionConfidence (fun _ : Fin p ↦ d) = 1 := by
  rw [directionConfidence_apply,
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (windowCoordStd_const d ⟨0, hD⟩), sub_zero]

/-- Characterization of zero directional confidence: for unit-bounded direction histories
($\forall r,\, \|u_r\| \le 1$), `directionConfidence u = 0` iff every coordinate standard deviation
equals $1$. -/
theorem directionConfidence_eq_zero_iff {D p : ℕ} {u : Fin p → EuclideanSpace ℝ (Fin D)}
    (hu : ∀ r, ‖u r‖ ≤ 1) :
    directionConfidence u = 0 ↔ ∀ i, windowCoordStd u i = 1 := by
  rw [directionConfidence_apply, sub_eq_zero]
  constructor
  · intro hprod i
    have hnn : ∀ j : Fin D, 0 ≤ windowCoordStd u j := fun j ↦ windowCoordStd_nonneg u j
    have hle : ∀ j : Fin D, windowCoordStd u j ≤ 1 := fun j ↦ windowCoordStd_le_one hu j
    by_contra hne
    have hlt : windowCoordStd u i < 1 := lt_of_le_of_ne (hle i) hne
    have herase := Finset.mul_prod_erase Finset.univ (windowCoordStd u) (Finset.mem_univ i)
    have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, windowCoordStd u j :=
      Finset.prod_nonneg fun j _ ↦ hnn j
    have hrest_le : ∏ j ∈ Finset.univ.erase i, windowCoordStd u j ≤ 1 :=
      finset_prod_le_one (Finset.univ.erase i) (fun j _ ↦ hnn j) (fun j _ ↦ hle j)
    rcases eq_or_lt_of_le hrest_nn with hzero | hpos
    · rw [← hzero, mul_zero] at herase
      linarith
    · have hmul_lt : windowCoordStd u i * (∏ j ∈ Finset.univ.erase i, windowCoordStd u j) < 1 :=
        (mul_lt_mul_of_pos_right hlt hpos).trans_le (by linarith)
      linarith
  · intro hall
    simp_rw [hall, Finset.prod_const_one]

/-- For any odd window length $p = 2m + 1$ (such as $p = 5$) in positive parameter dimension
$0 < D$ and any unit-bounded direction history $\forall r,\, \|u_r\| \le 1$, directional confidence
is strictly positive (`0 < directionConfidence u`). -/
theorem directionConfidence_odd_pos {D m : ℕ} (hD : 0 < D)
    {u : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin D)} (hu : ∀ r, ‖u r‖ ≤ 1) :
    0 < directionConfidence u := by
  refine lt_of_le_of_ne (directionConfidence_mem_Icc hu).1 fun hzero ↦ ?_
  have hall := (directionConfidence_eq_zero_iff hu).mp hzero.symm
  have hlt : windowCoordStd u ⟨0, hD⟩ < 1 :=
    scalarStd_odd_lt_one fun r ↦ by
      have h := PiLp.norm_apply_le (u r) ⟨0, hD⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans (hu r)
  linarith [hall ⟨0, hD⟩]

/-- Integration of `directionConfidence` with `localTrustBox`: for any window of `unitStepDir`
vectors, the induced Local Sampling trust region around $\mu_{\mathrm{curr}} \in
\mathrm{paramBox}(\mu_{\min}, \mu_{\max})$ contains $\mu_{\mathrm{curr}}$ and stays inside
`paramBox μMin μMax`. -/
theorem localTrustBox_unitStepDir_window_valid {D p : ℕ}
    {μMin μMax μCurr : EuclideanSpace ℝ (Fin D)} (hCurr : μCurr ∈ paramBox μMin μMax)
    (prevs targets : Fin p → EuclideanSpace ℝ (Fin D)) :
    let u := fun r ↦ unitStepDir (prevs r) (targets r)
    μCurr ∈ localTrustBox μMin μMax μCurr (directionConfidence u) ∧
      localTrustBox μMin μMax μCurr (directionConfidence u) ⊆ paramBox μMin μMax := by
  intro u
  have hu : ∀ r, ‖u r‖ ≤ 1 := fun r ↦ norm_unitStepDir_le_one (prevs r) (targets r)
  have hγ := directionConfidence_mem_Icc hu
  exact ⟨mem_localTrustBox_self hCurr hγ.2, localTrustBox_subset_paramBox hCurr hγ⟩

end WindowConfidence

end Papers.arxiv_2505_00782
