module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Mengyao Xia, Na Ou, "Stochastic
   Finite Volume Approximation with Clustering in the Parameter Space for the Forward
   Uncertainty Quantification of Differential Equations with Random Parameters",
   arXiv:2510.12109, https://arxiv.org/abs/2510.12109. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Finite Volume Schemes with Parameter-Space Clustering

Formalization of Sections 2, 3, and 5 of Zhao Zhang, Mengyao Xia, and Na Ou,
*"Stochastic Finite Volume Approximation with Clustering in the Parameter Space for the Forward
Uncertainty Quantification of Differential Equations with Random Parameters"* (`arXiv:2510.12109`):

1. **Section 2.1 — Parameter-space partitions and cell conditional expectations**:
   a.e.-disjoint measurable parameter-space partitions (`IsParameterPartition`), conditional cell
   expectation (`sfvCondExp`, Eq. (2)) via Mathlib's `MeasureTheory.average` (`⨍ y in ω_j, u y ∂P`),
   and total expectation decomposition across parameter cells.
2. **Section 2.2 & Section 3 — Kraichnan–Orszag three-mode SFV and SFV-cluster schemes**:
   the nonlinear ODE right-hand side (`koRhs`, Eqs. (3) and (6)), exact quadratic
   and bilinear first integrals ($z_1^2 + z_2^2 + z_3^2$ and $z_1 z_2$) along differentiable
   solutions, space-time-parameter integral balance (Eq. (5)), forward Euler cell balance (Eq. (7)),
   quadrature approximation (Eqs. (8)–(9)), piecewise-constant SFV scheme
   (Eq. (10)), and Monte Carlo cluster reduction (Eq. (22)).
3. **Section 2.3 & Section 3 — Hyperbolic Buckley–Leverett SFV and SFV-cluster schemes**:
   the fractional-flow flux (`buckleyLeverettFlux`, Eq. (12)), denominator
   positivity, range in $[0, 1]$, derivative and monotonicity on $[0, 1]$, Riemann initial data
   (`riemannInitialData`, Eq. (13)), cell integral balance
   (Eq. (14)), forward Euler cell-average evolution (Eq. (15)), continuous-quadrature RK4 update
   (Eq. (16)), quadrature numerical fluxes (`sfvQuadFlux`, Eqs. (17)–(18)), discrete forward
   Euler scheme (Eq. (19)),
   telescoping physical-cell mass conservation, discrete RK4 update (Eqs. (20)–(21)) built on
   `rk4Stage1`–`rk4Stage4` and
   `rk4Step`, and Monte Carlo cluster flux reduction (Eq. (23)).
4. **Section 3 — Parameter-space $K$-means clustering**:
   within-cluster sum-of-squares objective, nearest-centroid Voronoi assignment, empirical centroid
   recalculation, and one-step Lloyd WCSS descent via `PaperLib.Statistics.Clustering.KMeans`.
5. **Section 5 — Benchmark test cases**:
   1D Kraichnan–Orszag initial data (`ko1DInit`, Eq. (24)), 2D Kraichnan–Orszag discontinuous
   probability density (`ko2DPdf`, Eq. (25)) with normalization constant $M = 11$,
   nonnegativity, jump discontinuity at $0$, and exact unit integral on $[-1, 1]$, 2D initial data
   (`ko2DInit`, Eq. (26)), and 5D piecewise Buckley–Leverett random parameter (`bl5DAlpha`).

## Main declarations

- `Papers.arxiv_2510_12109.IsParameterPartition`, `Papers.arxiv_2510_12109.sfvCondExp`,
  `Papers.arxiv_2510_12109.integral_eq_sum_mul_sfvCondExp`: Section 2.1 parameter partition and
  cell conditional expectation (Eq. (2)).
- `Papers.arxiv_2510_12109.koRhs`, `Papers.arxiv_2510_12109.deriv_koEnergy_eq_zero`,
  `Papers.arxiv_2510_12109.deriv_koCross_eq_zero`,
  `Papers.arxiv_2510_12109.ko_cell_time_integral_balance`,
  `Papers.arxiv_2510_12109.koSfvCellBalance`,
  `Papers.arxiv_2510_12109.koSfvCellBalance_mcCluster_iff`: Section 2.2 and Section 3
  Kraichnan–Orszag ODE system and SFV / SFV-cluster discretizations (Eqs. (3)–(10), (22)).
- `Papers.arxiv_2510_12109.buckleyLeverettFlux`,
  `Papers.arxiv_2510_12109.buckleyLeverettFlux_monoOn_Icc`,
  `Papers.arxiv_2510_12109.riemannInitialData`,
  `Papers.arxiv_2510_12109.sfvQuadFlux`,
  `Papers.arxiv_2510_12109.sfvQuadFlux_mcCluster`,
  `Papers.arxiv_2510_12109.sfvDiscreteEulerBalance`,
  `Papers.arxiv_2510_12109.sfvDiscreteEuler_mass_conservation`,
  `Papers.arxiv_2510_12109.sfvDiscreteRk4Step`,
  `Papers.arxiv_2510_12109.sfvDiscreteRk4Step_eq_stages`: Section 2.3 and Section 3
  Buckley–Leverett flux, Euler and RK4 SFV schemes, and Monte Carlo cluster flux (Eqs. (11)–(21),
  (23)).
- `Papers.arxiv_2510_12109.sfvKMeansObjective`,
  `Papers.arxiv_2510_12109.sfvKMeans_lloydStep_le`: Section 3 $K$-means clustering objective and
  one-step descent.
- `Papers.arxiv_2510_12109.ko1DInit`, `Papers.arxiv_2510_12109.ko2DPdf`,
  `Papers.arxiv_2510_12109.intervalIntegral_ko2DPdf_eq_one`,
  `Papers.arxiv_2510_12109.ko2DInit`, `Papers.arxiv_2510_12109.bl5DAlpha`: Section 5 test cases
  (Eqs. (24)–(26)).

## Source correspondence

- `manuscript.tex:150-162`: `IsParameterPartition`, `sfvCondExp`, `sfvCondExp_eq_div_setIntegral`,
  `mul_sfvCondExp_eq_setIntegral`, `integral_eq_sum_mul_sfvCondExp`.
- `manuscript.tex:163-203`: `koRhs`,
  `koRhs_dot_self`, `koRhs_cross_first_two`, `deriv_koEnergy_eq_zero`, `deriv_koCross_eq_zero`,
  `ko_cell_time_integral_balance`, `quadCellProb`, `koQuadRhs`, `koSfvCellBalance`,
  `koSfvCellBalance_const_cell`.
- `manuscript.tex:213-310`:
  `buckleyLeverettFlux`, `buckleyLeverettDenom_pos`, `buckleyLeverettFlux_nonneg`,
  `buckleyLeverettFlux_le_one`, `hasDerivAt_buckleyLeverettFlux`, `buckleyLeverettFlux_monoOn_Icc`,
  `riemannInitialData`, `bl_spatial_cell_flux_integral`, `sfvContinuousSpatialOp`,
  `sfvContinuousEulerBalance`, `sfvContinuousRk4Step`, `sfvQuadFlux`, `sfvDiscreteSpatialOp`,
  `sfvDiscreteEulerBalance`, `sfvDiscreteEulerBalance_iff_update`,
  `sfvDiscreteEuler_mass_conservation`, `sfvDiscreteRk4Step`, `sfvDiscreteRk4Step_eq_stages`.
- `manuscript.tex:312-346`: `quadCellProb_mcCluster`,
  `koSfvCellBalance_mcCluster_iff`, `sfvQuadFlux_mcCluster`, `sfvKMeansObjective`,
  `sfvKMeans_voronoi_le`, `sfvKMeans_centroid_le`, `sfvKMeans_lloydStep_le`.
- `manuscript.tex:589-711`: `ko1DInit`, `ko2DPdf`,
  `ko2DPdf_nonneg`, `ko2DPdf_jump_right_sub_left`, `intervalIntegral_ko2DPdf_eq_one`, `ko2DInit`,
  `bl5DAlpha`, `MemBl5DSupport`, `bl5DAlpha_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_12109

open MeasureTheory ProbabilityTheory
open scoped Interval

/-! ## Section 2.1: Parameter-Space Partition and Conditional Expectation -/

section ParameterPartition

variable {Ω κ E : Type*} [MeasurableSpace Ω]

/-- Measure-theoretic parameter-space partition $\{\omega_j\}_{j \in C}$ of $(\Omega, \mu)$ into
measurable, pairwise disjoint cells whose union covers $\Omega$ up to a $\mu$-null set
(`manuscript.tex:155-156`). -/
def IsParameterPartition (μ : Measure Ω) (C : Finset κ) (ω : κ → Set Ω) : Prop :=
  (∀ k ∈ C, MeasurableSet (ω k)) ∧
    (C : Set κ).PairwiseDisjoint ω ∧
    (⋃ k ∈ C, ω k) =ᵐ[μ] (Set.univ : Set Ω)

/-- Unfolding lemma for `IsParameterPartition`. -/
lemma isParameterPartition_def (μ : Measure Ω) (C : Finset κ) (ω : κ → Set Ω) :
    IsParameterPartition μ C ω =
      ((∀ k ∈ C, MeasurableSet (ω k)) ∧
        (C : Set κ).PairwiseDisjoint ω ∧
        (⋃ k ∈ C, ω k) =ᵐ[μ] (Set.univ : Set Ω)) := by rfl

/-- Logical equivalence unfolding `IsParameterPartition`. -/
@[simp, grind =]
lemma isParameterPartition_iff (μ : Measure Ω) (C : Finset κ) (ω : κ → Set Ω) :
    IsParameterPartition μ C ω ↔
      (∀ k ∈ C, MeasurableSet (ω k)) ∧
        (C : Set κ).PairwiseDisjoint ω ∧
        (⋃ k ∈ C, ω k) =ᵐ[μ] (Set.univ : Set Ω) := by rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conditional expectation
$E(u_h \mid \omega_j) = (\int_{\omega_j} dP)^{-1} \int_{\omega_j} u_h \, dP$
of $u_h$ on a parameter cell $\omega_j$ (Eq. (2), `manuscript.tex:157-159`), defined via Mathlib's
set average `⨍ y in s, u y ∂μ`. -/
noncomputable def sfvCondExp (μ : Measure Ω) (u : Ω → E) (s : Set Ω) : E :=
  ⨍ y in s, u y ∂μ

/-- Unfolding lemma for `sfvCondExp`. -/
lemma sfvCondExp_def (μ : Measure Ω) (u : Ω → E) (s : Set Ω) :
    sfvCondExp μ u s = ⨍ y in s, u y ∂μ := by rfl

/-- Pointwise evaluation of `sfvCondExp` as $(\mu(s))^{-1} \int_s u(y) \, d\mu(y)$. -/
@[simp, grind =]
lemma sfvCondExp_apply (μ : Measure Ω) (u : Ω → E) (s : Set Ω) :
    sfvCondExp μ u s = (μ.real s)⁻¹ • ∫ y in s, u y ∂μ := by
  rw [sfvCondExp_def, setAverage_eq]

/-- For real-valued solutions $u_h : \Omega \to \mathbb{R}$, the cell conditional expectation
equals the ratio $\frac{\int_{\omega_j} u_h \, dP}{P(\omega_j)}$ (Eq. (2),
`manuscript.tex:157-159`). -/
theorem sfvCondExp_eq_div_setIntegral (μ : Measure Ω) (u : Ω → ℝ) (s : Set Ω) :
    sfvCondExp μ u s = (∫ y in s, u y ∂μ) / μ.real s := by
  rw [sfvCondExp_apply, smul_eq_mul, div_eq_inv_mul]

/-- Multiplying the cell conditional expectation $E(u_h \mid \omega_j)$ by the cell measure
$P(\omega_j) > 0$ recovers the cell integral $\int_{\omega_j} u_h \, dP$. -/
theorem mul_sfvCondExp_eq_setIntegral (μ : Measure Ω) (u : Ω → E) {s : Set Ω}
    (hs0 : μ.real s ≠ 0) :
    μ.real s • sfvCondExp μ u s = ∫ y in s, u y ∂μ := by
  rw [sfvCondExp_apply, smul_inv_smul₀ hs0]

/-- Across a parameter-space partition $\{\omega_k\}_{k \in C}$ of $(\Omega, \mu)$, the full
integral $\int_\Omega u \, d\mu$ decomposes as the sum of the cell integrals
$\sum_{k \in C} \int_{\omega_k} u \, d\mu$. -/
theorem integral_eq_sum_setIntegral_of_isParameterPartition {μ : Measure Ω} {C : Finset κ}
    {ω : κ → Set Ω} (hpart : IsParameterPartition μ C ω) {u : Ω → E} (hu : Integrable u μ) :
    ∫ y, u y ∂μ = ∑ k ∈ C, ∫ y in ω k, u y ∂μ := by
  rcases hpart with ⟨hmeas, hdisj, hcov⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set hcov,
    integral_biUnion_finset C hmeas hdisj fun k _ ↦ hu.integrableOn]

/-- **Law of total expectation across SFV parameter cells**: for any parameter-space partition
$\{\omega_k\}_{k \in C}$ into cells of positive finite measure, the full expectation decomposes as
$\int_\Omega u \, d\mu = \sum_{k \in C} \mu(\omega_k) E(u \mid \omega_k)$. -/
theorem integral_eq_sum_mul_sfvCondExp {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    (hpart : IsParameterPartition μ C ω) (hpos : ∀ k ∈ C, μ.real (ω k) ≠ 0)
    {u : Ω → E} (hu : Integrable u μ) :
    ∫ y, u y ∂μ = ∑ k ∈ C, μ.real (ω k) • sfvCondExp μ u (ω k) := by
  rw [integral_eq_sum_setIntegral_of_isParameterPartition hpart hu]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact (mul_sfvCondExp_eq_setIntegral μ u (hpos k hk)).symm

end ParameterPartition

/-! ## Section 2.2 & Section 3: Kraichnan–Orszag Three-Mode Problem and SFV-Cluster Scheme -/

section KraichnanOrszag

/-- Right-hand side vector field $f(z_1, z_2, z_3) = (z_1 z_3, -z_2 z_3, -z_1^2 + z_2^2)$ of the
Kraichnan–Orszag three-mode ODE system (Eqs. (3) and (6),
`manuscript.tex:165-168, 179-181`). -/
def koRhs (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 0 * z 2, -z 1 * z 2, -(z 0) ^ 2 + (z 1) ^ 2]

/-- Unfolding lemma for `koRhs`. -/
lemma koRhs_def (z : Fin 3 → ℝ) :
    koRhs z = ![z 0 * z 2, -z 1 * z 2, -(z 0) ^ 2 + (z 1) ^ 2] := by rfl

/-- First mode component $f_1(z) = z_1 z_3$ of `koRhs`. -/
@[simp, grind =]
lemma koRhs_zero (z : Fin 3 → ℝ) : koRhs z 0 = z 0 * z 2 := by rfl

/-- Second mode component $f_2(z) = -z_2 z_3$ of `koRhs`. -/
@[simp, grind =]
lemma koRhs_one (z : Fin 3 → ℝ) : koRhs z 1 = -z 1 * z 2 := by rfl

/-- Third mode component $f_3(z) = -z_1^2 + z_2^2$ of `koRhs`. -/
@[simp, grind =]
lemma koRhs_two (z : Fin 3 → ℝ) : koRhs z 2 = -(z 0) ^ 2 + (z 1) ^ 2 := by rfl

/-- Pointwise orthogonality $z_1 f_1(z) + z_2 f_2(z) + z_3 f_3(z) = 0$ of the Kraichnan–Orszag
vector field. -/
theorem koRhs_dot_self (z : Fin 3 → ℝ) :
    z 0 * koRhs z 0 + z 1 * koRhs z 1 + z 2 * koRhs z 2 = 0 := by
  simp only [koRhs_zero, koRhs_one, koRhs_two]
  ring

/-- Pointwise bilinear cancellation $z_1 f_2(z) + z_2 f_1(z) = 0$ of the first two modes of the
Kraichnan–Orszag vector field. -/
theorem koRhs_cross_first_two (z : Fin 3 → ℝ) :
    z 0 * koRhs z 1 + z 1 * koRhs z 0 = 0 := by
  simp only [koRhs_zero, koRhs_one]
  ring

/-- **Energy conservation of the Kraichnan–Orszag ODE system** (Eq. (3)): along any
differentiable trajectory $t \mapsto z(t)$ satisfying $z_i'(t) = f_i(z(t))$, the quadratic energy
$z_1(t)^2 + z_2(t)^2 + z_3(t)^2$ has zero time derivative. -/
theorem deriv_koEnergy_eq_zero {z : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hd : ∀ i : Fin 3, HasDerivAt (fun s ↦ z s i) (koRhs (z t) i) t) :
    deriv (fun s ↦ (z s 0) ^ 2 + (z s 1) ^ 2 + (z s 2) ^ 2) t = 0 := by
  have h0 := (hd 0).pow 2
  have h1 := (hd 1).pow 2
  have h2 := (hd 2).pow 2
  have hsum := ((h0.add h1).add h2).deriv
  change deriv (fun s ↦ (z s 0) ^ 2 + (z s 1) ^ 2 + (z s 2) ^ 2) t = _ at hsum
  rw [hsum]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, koRhs_zero, koRhs_one, koRhs_two]
  ring

/-- **Bilinear conservation law of the Kraichnan–Orszag ODE system** (Eq. (3)):
along any differentiable trajectory $t \mapsto z(t)$ satisfying $z_i'(t) = f_i(z(t))$, the product
$z_1(t) z_2(t)$ has zero time derivative. -/
theorem deriv_koCross_eq_zero {z : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hd : ∀ i : Fin 3, HasDerivAt (fun s ↦ z s i) (koRhs (z t) i) t) :
    deriv (fun s ↦ z s 0 * z s 1) t = 0 := by
  have hmul := ((hd 0).mul (hd 1)).deriv
  change deriv (fun s ↦ z s 0 * z s 1) t = _ at hmul
  rw [hmul]
  simp only [koRhs_zero, koRhs_one]
  ring

/-- **Space-time-parameter finite volume integral balance for the Kraichnan–Orszag system**
(Eq. (5), `manuscript.tex:175-177`): integrating $\frac{dz_i}{dt} \rho(y) = f_i(z) \rho(y)$ over
$[t_n, t_{n+1}]$ and $\omega_k$ yields the exact time-difference integral on the left-hand side of
Eq. (7). -/
theorem ko_cell_time_integral_balance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (z : ℝ → Ω → Fin 3 → ℝ) (i : Fin 3) (t_n t_next : ℝ)
    (hderiv : ∀ y ∈ ω_k, ∀ t ∈ Set.uIcc t_n t_next,
      HasDerivAt (fun s ↦ z s y i) (koRhs (z t y) i) t)
    (hMeas : MeasurableSet ω_k)
    (hInt : ∀ y ∈ ω_k, IntervalIntegrable (fun t ↦ koRhs (z t y) i) volume t_n t_next) :
    ∫ y in ω_k, (∫ t in t_n..t_next, koRhs (z t y) i * ρ y) ∂μ =
      ∫ y in ω_k, (z t_next y i - z t_n y i) * ρ y ∂μ := by
  refine setIntegral_congr_fun hMeas fun y hy ↦ ?_
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv y hy) (hInt y hy)]

/-- Approximated probability measure $P_h(\omega_k) = \sum_{m \in S} \rho(y_m) \beta_m$ of a
parameter cell $\omega_k$ using quadrature nodes $y_m$ and weights $\beta_m$
(`manuscript.tex:202, 276`). -/
def quadCellProb {m Ω : Type*} (S : Finset m) (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) : ℝ :=
  ∑ j ∈ S, ρ (y j) * β j

/-- Unfolding lemma for `quadCellProb`. -/
lemma quadCellProb_def {m Ω : Type*} (S : Finset m) (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) :
    quadCellProb S y ρ β = ∑ j ∈ S, ρ (y j) * β j := by rfl

/-- Pointwise evaluation of `quadCellProb`. -/
@[simp, grind =]
lemma quadCellProb_apply {m Ω : Type*} (S : Finset m) (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) :
    quadCellProb S y ρ β = ∑ j ∈ S, ρ (y j) * β j := by rfl

/-- Quadrature approximation $\sum_{m \in S} f_i(z(t_n, y_m)) \rho(y_m) \beta_m$ of the parameter
cell integral of $f_i$ on $\omega_k$ (Eqs. (8)–(10),
`manuscript.tex:193-201`). -/
def koQuadRhs {m Ω : Type*} (S : Finset m) (z_n : m → Fin 3 → ℝ) (y : m → Ω)
    (ρ : Ω → ℝ) (β : m → ℝ) (i : Fin 3) : ℝ :=
  ∑ j ∈ S, koRhs (z_n j) i * ρ (y j) * β j

/-- Unfolding lemma for `koQuadRhs`. -/
lemma koQuadRhs_def {m Ω : Type*} (S : Finset m) (z_n : m → Fin 3 → ℝ) (y : m → Ω)
    (ρ : Ω → ℝ) (β : m → ℝ) (i : Fin 3) :
    koQuadRhs S z_n y ρ β i = ∑ j ∈ S, koRhs (z_n j) i * ρ (y j) * β j := by rfl

/-- Pointwise evaluation of `koQuadRhs`. -/
@[simp, grind =]
lemma koQuadRhs_apply {m Ω : Type*} (S : Finset m) (z_n : m → Fin 3 → ℝ) (y : m → Ω)
    (ρ : Ω → ℝ) (β : m → ℝ) (i : Fin 3) :
    koQuadRhs S z_n y ρ β i = ∑ j ∈ S, koRhs (z_n j) i * ρ (y j) * β j := by rfl

/-- Piecewise-constant SFV cell-mean evolution relation for the Kraichnan–Orszag three-mode problem
(Eq. (10), `manuscript.tex:199-202`):
$(\bar{z}_{i,k}^{n+1} - \bar{z}_{i,k}^n) P_h(\omega_k)
  = \Delta t_n \sum_{m \in S} f_i(z(t_n, y_m)) \rho(y_m) \beta_m$. -/
def koSfvCellBalance {m Ω : Type*} (S : Finset m) (zBarNext zBarCurr : Fin 3 → ℝ)
    (dt : ℝ) (z_n : m → Fin 3 → ℝ) (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) (i : Fin 3) : Prop :=
  (zBarNext i - zBarCurr i) * quadCellProb S y ρ β = dt * koQuadRhs S z_n y ρ β i

/-- Unfolding lemma for `koSfvCellBalance`. -/
lemma koSfvCellBalance_def {m Ω : Type*} (S : Finset m) (zBarNext zBarCurr : Fin 3 → ℝ)
    (dt : ℝ) (z_n : m → Fin 3 → ℝ) (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) (i : Fin 3) :
    koSfvCellBalance S zBarNext zBarCurr dt z_n y ρ β i =
      ((zBarNext i - zBarCurr i) * quadCellProb S y ρ β = dt * koQuadRhs S z_n y ρ β i) := by rfl

/-- Logical equivalence unfolding `koSfvCellBalance`. -/
@[simp, grind =]
lemma koSfvCellBalance_iff {m Ω : Type*} (S : Finset m) (zBarNext zBarCurr : Fin 3 → ℝ)
    (dt : ℝ) (z_n : m → Fin 3 → ℝ) (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) (i : Fin 3) :
    koSfvCellBalance S zBarNext zBarCurr dt z_n y ρ β i ↔
      (zBarNext i - zBarCurr i) * quadCellProb S y ρ β = dt * koQuadRhs S z_n y ρ β i := by rfl

/-- When the solution is piecewise constant on cell $\omega_k$ ($z(t_n, y_m) = \bar{z}_k^n$ for all
$m \in S$) and $P_h(\omega_k) \neq 0$, Eq. (10) reduces to the decoupled explicit
Euler update $\bar{z}_{i,k}^{n+1} = \bar{z}_{i,k}^n + \Delta t_n f_i(\bar{z}_k^n)$ on cell
$\omega_k$. -/
theorem koSfvCellBalance_const_cell {m Ω : Type*} (S : Finset m)
    (zBarNext zBarCurr : Fin 3 → ℝ) (dt : ℝ) (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) (i : Fin 3)
    (hP : quadCellProb S y ρ β ≠ 0) :
    koSfvCellBalance S zBarNext zBarCurr dt (fun _ ↦ zBarCurr) y ρ β i ↔
      zBarNext i = zBarCurr i + dt * koRhs zBarCurr i := by
  rw [koSfvCellBalance_iff, koQuadRhs_apply]
  have hsum : (∑ j ∈ S, koRhs zBarCurr i * ρ (y j) * β j) =
      koRhs zBarCurr i * quadCellProb S y ρ β := by
    rw [quadCellProb_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← mul_assoc, mul_eq_mul_right_iff]
  simp only [or_iff_left hP, sub_eq_iff_eq_add']

/-- Under Monte Carlo sampling with $N$ total samples, uniform sample weight $\rho(y_m) = 1/N$, and
unit quadrature weight $\beta_m = 1$, a cluster $S$ of cardinality $M = |S|$ has approximated cell
probability $P_h(\omega_k) = M / N$ (`manuscript.tex:318`). -/
theorem quadCellProb_mcCluster {m Ω : Type*} (S : Finset m) (y : m → Ω) (N : ℕ) :
    quadCellProb S y (fun _ ↦ 1 / (N : ℝ)) (fun _ ↦ 1) = (S.card : ℝ) / (N : ℝ) := by
  simp [quadCellProb_apply, div_eq_mul_inv]

/-- **SFV-Cluster discrete evolution equation for the Kraichnan–Orszag system** (Eq. (22),
`manuscript.tex:319-321`): under Monte Carlo cluster weights $\rho(y_m) = 1/N$ and $\beta_m = 1$
with $N \neq 0$ and $M = |S|$, Eq. (10) is equivalent to
$(\bar{z}_{i,k}^{n+1} - \bar{z}_{i,k}^n) M = \Delta t_n \sum_{m \in S} f_i(z(t_n, y_m))$. -/
theorem koSfvCellBalance_mcCluster_iff {m Ω : Type*} (S : Finset m)
    (zBarNext zBarCurr : Fin 3 → ℝ) (dt : ℝ) (z_n : m → Fin 3 → ℝ) (y : m → Ω) {N : ℕ}
    (hN : N ≠ 0) (i : Fin 3) :
    koSfvCellBalance S zBarNext zBarCurr dt z_n y (fun _ ↦ 1 / (N : ℝ)) (fun _ ↦ 1) i ↔
      (zBarNext i - zBarCurr i) * (S.card : ℝ) = dt * ∑ j ∈ S, koRhs (z_n j) i := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [koSfvCellBalance_iff, quadCellProb_mcCluster, koQuadRhs_apply]
  have hrhs : (∑ j ∈ S, koRhs (z_n j) i * (1 / (N : ℝ)) * 1) =
      (∑ j ∈ S, koRhs (z_n j) i) / (N : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs, mul_div_assoc', mul_div_assoc', div_left_inj₀ hNr]

end KraichnanOrszag

/-! ## Section 2.3 & Section 3: Hyperbolic Buckley–Leverett Equation and SFV-Cluster Scheme -/

section BuckleyLeverett

/-- Buckley–Leverett fractional-flow flux function
$f(u; y) = \frac{u^2}{u^2 + \alpha(y)(1 - u)^2}$ (Eq. (12),
`manuscript.tex:220-223`). -/
noncomputable def buckleyLeverettFlux (α u : ℝ) : ℝ :=
  u ^ 2 / (u ^ 2 + α * (1 - u) ^ 2)

/-- Unfolding lemma for `buckleyLeverettFlux`. -/
lemma buckleyLeverettFlux_def (α u : ℝ) :
    buckleyLeverettFlux α u = u ^ 2 / (u ^ 2 + α * (1 - u) ^ 2) := by rfl

/-- Pointwise evaluation of `buckleyLeverettFlux`. -/
@[simp, grind =]
lemma buckleyLeverettFlux_apply (α u : ℝ) :
    buckleyLeverettFlux α u = u ^ 2 / (u ^ 2 + α * (1 - u) ^ 2) := by rfl

/-- For $\alpha > 0$, the denominator $u^2 + \alpha(1 - u)^2$ of the Buckley–Leverett flux is
strictly positive for every $u \in \mathbb{R}$. -/
theorem buckleyLeverettDenom_pos {α : ℝ} (hα : 0 < α) (u : ℝ) :
    0 < u ^ 2 + α * (1 - u) ^ 2 := by
  by_cases hu : u = 0
  · subst hu; norm_num; exact hα
  · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    have h2 : 0 ≤ α * (1 - u) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
    linarith

/-- At $u = 0$, the Buckley–Leverett flux vanishes. -/
lemma buckleyLeverettFlux_zero (α : ℝ) : buckleyLeverettFlux α 0 = 0 := by
  simp [buckleyLeverettFlux_apply]

/-- At $u = 1$, the Buckley–Leverett flux equals $1$. -/
lemma buckleyLeverettFlux_one (α : ℝ) : buckleyLeverettFlux α 1 = 1 := by
  simp [buckleyLeverettFlux_apply]

/-- For $\alpha \ge 0$, the Buckley–Leverett flux satisfies $0 \le f(u; y)$ for all
$u \in \mathbb{R}$. -/
theorem buckleyLeverettFlux_nonneg {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    0 ≤ buckleyLeverettFlux α u := by
  rw [buckleyLeverettFlux_apply]
  positivity

/-- For $\alpha \ge 0$, the Buckley–Leverett flux satisfies $f(u; y) \le 1$ for all
$u \in \mathbb{R}$. -/
theorem buckleyLeverettFlux_le_one {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    buckleyLeverettFlux α u ≤ 1 := by
  rw [buckleyLeverettFlux_apply]
  by_cases hden : u ^ 2 + α * (1 - u) ^ 2 = 0
  · rw [hden, div_zero]; norm_num
  · have hpos : 0 < u ^ 2 + α * (1 - u) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hpos]
    have h2 : 0 ≤ α * (1 - u) ^ 2 := mul_nonneg hα (sq_nonneg _)
    linarith

/-- Exact derivative $\frac{\partial f}{\partial u}(u; y)
  = \frac{2 \alpha u (1 - u)}{(u^2 + \alpha(1 - u)^2)^2}$ of the Buckley–Leverett flux for
$\alpha > 0$. -/
theorem hasDerivAt_buckleyLeverettFlux {α : ℝ} (hα : 0 < α) (u : ℝ) :
    HasDerivAt (buckleyLeverettFlux α)
      (2 * α * u * (1 - u) / (u ^ 2 + α * (1 - u) ^ 2) ^ 2) u := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    have h := (hasDerivAt_id' u).pow 2
    exact h.congr_deriv (by norm_num)
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
    exact h.congr_deriv (by ring)
  have hden2 : HasDerivAt (fun x : ℝ ↦ α * (1 - x) ^ 2) (-2 * α * (1 - u)) u := by
    have h := (hsub.pow 2).const_mul α
    exact h.congr_deriv (by push_cast; ring)
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 + α * (1 - x) ^ 2)
      (2 * u + -2 * α * (1 - u)) u := hnum.add hden2
  exact (hnum.div hden (buckleyLeverettDenom_pos hα u).ne').congr_deriv (by ring)

/-- On the physical saturation interval $[0, 1]$, the Buckley–Leverett flux $u \mapsto f(u; y)$ is
monotone nondecreasing for every $\alpha > 0$, yielding nonnegative characteristic wave speed
$\partial_u f \ge 0$ for the upwind flux (`manuscript.tex:221, 276`). -/
theorem buckleyLeverettFlux_monoOn_Icc {α : ℝ} (hα : 0 < α) :
    MonotoneOn (buckleyLeverettFlux α) (Set.Icc 0 1) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · rw [buckleyLeverettFlux_apply, buckleyLeverettFlux_apply,
      div_le_div_iff₀ (buckleyLeverettDenom_pos hα u) (buckleyLeverettDenom_pos hα v)]
    have hdiff :
        v ^ 2 * (u ^ 2 + α * (1 - u) ^ 2) - u ^ 2 * (v ^ 2 + α * (1 - v) ^ 2) =
          α * (v - u) * (u * (1 - v) + v * (1 - u)) := by ring
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hv0 : 0 ≤ v := hv.1
    have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
    have hpos : 0 ≤ α * (v - u) * (u * (1 - v) + v * (1 - u)) := by positivity
    linarith

/-- Riemann initial data $u_0(x) = u_L$ for $x < x_0$ and $u_R$ for $x > x_0$ (Eq. (13),
`manuscript.tex:225-232`). -/
noncomputable def riemannInitialData (uL uR x0 x : ℝ) : ℝ :=
  if x < x0 then uL else if x0 < x then uR else (uL + uR) / 2

/-- Unfolding lemma for `riemannInitialData`. -/
lemma riemannInitialData_def (uL uR x0 x : ℝ) :
    riemannInitialData uL uR x0 x =
      if x < x0 then uL else if x0 < x then uR else (uL + uR) / 2 := by rfl

/-- Evaluation of `riemannInitialData` to the left of $x_0$ ($x < x_0$). -/
@[simp, grind =]
lemma riemannInitialData_of_lt (uL uR x0 : ℝ) {x : ℝ} (hx : x < x0) :
    riemannInitialData uL uR x0 x = uL := by
  simp [riemannInitialData_def, hx]

/-- Evaluation of `riemannInitialData` to the right of $x_0$ ($x > x_0$). -/
@[simp, grind =]
lemma riemannInitialData_of_gt (uL uR x0 : ℝ) {x : ℝ} (hx : x0 < x) :
    riemannInitialData uL uR x0 x = uR := by
  have hnot : ¬ x < x0 := not_lt.mpr hx.le
  simp [riemannInitialData_def, hnot, hx]

/-- **Spatial cell flux integral identity for the Buckley–Leverett conservation law**
(Eqs. (14)–(15),
`manuscript.tex:234-242`): integrating $\frac{\partial f(u; y)}{\partial x} \rho(y)$ over a physical
cell $\Delta x_i = [x_L, x_R]$ and parameter cell $\omega_k$ yields the interface flux difference
$\int_{\omega_k} [f(u(x_R, t_n, y); y) - f(u(x_L, t_n, y); y)] \rho(y) \, dy$. -/
theorem bl_spatial_cell_flux_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (flux fluxDeriv : ℝ → Ω → ℝ) (xL xR : ℝ)
    (hderiv : ∀ y ∈ ω_k, ∀ x ∈ Set.uIcc xL xR,
      HasDerivAt (fun s ↦ flux s y) (fluxDeriv x y) x)
    (hMeas : MeasurableSet ω_k)
    (hInt : ∀ y ∈ ω_k, IntervalIntegrable (fun x ↦ fluxDeriv x y) volume xL xR) :
    ∫ y in ω_k, (∫ x in xL..xR, fluxDeriv x y * ρ y) ∂μ =
      ∫ y in ω_k, (flux xR y - flux xL y) * ρ y ∂μ := by
  refine setIntegral_congr_fun hMeas fun y hy ↦ ?_
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv y hy) (hInt y hy)]

/-- Continuous-parameter SFV spatial operator
$\mathcal{L}_{i,k}(u) = -\frac{1}{|\Delta x_i| P(\omega_k)}
  \int_{\omega_k} [f(u(x_{i+1/2}, t, y); y) - f(u(x_{i-1/2}, t, y); y)] \rho(y) \, dy$
(`manuscript.tex:268-275`). -/
noncomputable def sfvContinuousSpatialOp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (dx_i : ℝ) (fluxRight fluxLeft : Ω → ℝ) : ℝ :=
  -(1 / (dx_i * ∫ y in ω_k, ρ y ∂μ)) * ∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ

/-- Unfolding lemma for `sfvContinuousSpatialOp`. -/
lemma sfvContinuousSpatialOp_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (dx_i : ℝ) (fluxRight fluxLeft : Ω → ℝ) :
    sfvContinuousSpatialOp μ ω_k ρ dx_i fluxRight fluxLeft =
      -(1 / (dx_i * ∫ y in ω_k, ρ y ∂μ)) * ∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ := by
  rfl

/-- Pointwise evaluation of `sfvContinuousSpatialOp`. -/
@[simp, grind =]
lemma sfvContinuousSpatialOp_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (dx_i : ℝ) (fluxRight fluxLeft : Ω → ℝ) :
    sfvContinuousSpatialOp μ ω_k ρ dx_i fluxRight fluxLeft =
      -(1 / (dx_i * ∫ y in ω_k, ρ y ∂μ)) * ∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ := by
  rfl

/-- Forward Euler cell-average evolution equation for the Buckley–Leverett SFV scheme (Eq. (15),
`manuscript.tex:239-243`):
$|\Delta x_i| P(\omega_k) \frac{\bar{u}_{i,k}^{n+1} - \bar{u}_{i,k}^n}{\Delta t}
  + \int_{\omega_k} [f(u(x_{i+1/2}, t_n, y); y) - f(u(x_{i-1/2}, t_n, y); y)] \rho(y) \, dy = 0$. -/
def sfvContinuousEulerBalance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (dx_i dt uNext uCurr : ℝ) (fluxRight fluxLeft : Ω → ℝ) : Prop :=
  dx_i * (∫ y in ω_k, ρ y ∂μ) * ((uNext - uCurr) / dt) +
    ∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ = 0

/-- Unfolding lemma for `sfvContinuousEulerBalance`. -/
lemma sfvContinuousEulerBalance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (dx_i dt uNext uCurr : ℝ) (fluxRight fluxLeft : Ω → ℝ) :
    sfvContinuousEulerBalance μ ω_k ρ dx_i dt uNext uCurr fluxRight fluxLeft =
      (dx_i * (∫ y in ω_k, ρ y ∂μ) * ((uNext - uCurr) / dt) +
        ∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ = 0) := by rfl

/-- Logical equivalence unfolding `sfvContinuousEulerBalance`. -/
@[simp, grind =]
lemma sfvContinuousEulerBalance_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) (dx_i dt uNext uCurr : ℝ) (fluxRight fluxLeft : Ω → ℝ) :
    sfvContinuousEulerBalance μ ω_k ρ dx_i dt uNext uCurr fluxRight fluxLeft ↔
      dx_i * (∫ y in ω_k, ρ y ∂μ) * ((uNext - uCurr) / dt) +
        ∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ = 0 := by rfl

/-- Equivalence between the integral conservation balance (Eq. (15)) and the explicit forward Euler
step $\bar{u}_{i,k}^{n+1} = \bar{u}_{i,k}^n + \Delta t \, \mathcal{L}_{i,k}(\bar{u}^n)$ when
$|\Delta x_i| \neq 0$, $P(\omega_k) \neq 0$, and $\Delta t \neq 0$. -/
theorem sfvContinuousEulerBalance_iff_update {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω_k : Set Ω) (ρ : Ω → ℝ) {dx_i dt : ℝ} (hdx : dx_i ≠ 0)
    (hP : (∫ y in ω_k, ρ y ∂μ) ≠ 0) (hdt : dt ≠ 0)
    (uNext uCurr : ℝ) (fluxRight fluxLeft : Ω → ℝ) :
    sfvContinuousEulerBalance μ ω_k ρ dx_i dt uNext uCurr fluxRight fluxLeft ↔
      uNext = uCurr + dt * sfvContinuousSpatialOp μ ω_k ρ dx_i fluxRight fluxLeft := by
  rw [sfvContinuousEulerBalance_iff, sfvContinuousSpatialOp_apply]
  have hprod : dx_i * (∫ y in ω_k, ρ y ∂μ) ≠ 0 := mul_ne_zero hdx hP
  constructor
  · intro h
    have h1 : dx_i * (∫ y in ω_k, ρ y ∂μ) * ((uNext - uCurr) / dt) =
        -(∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ) := eq_neg_of_add_eq_zero_left h
    have h2 : uNext - uCurr =
        -(1 / (dx_i * ∫ y in ω_k, ρ y ∂μ)) *
          (∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ) * dt := by
      calc uNext - uCurr
          = (dx_i * (∫ y in ω_k, ρ y ∂μ))⁻¹ *
              (dx_i * (∫ y in ω_k, ρ y ∂μ) * ((uNext - uCurr) / dt) * dt) := by
            field_simp [hprod, hdt]
        _ = -(1 / (dx_i * ∫ y in ω_k, ρ y ∂μ)) *
              (∫ y in ω_k, (fluxRight y - fluxLeft y) * ρ y ∂μ) * dt := by
            rw [h1]; ring
    linarith
  · intro h
    rw [h]
    field_simp [hprod, hdt]
    ring

/-- Fourth-order Runge–Kutta SFV update operator (Eq. (16),
`manuscript.tex:244-266`) built on `rk4Step` for an autonomous spatial SFV operator
$\mathcal{L} : E \to E$. -/
noncomputable def sfvContinuousRk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : E) : E :=
  rk4Step (fun _ ↦ L) dt 0 u

/-- Unfolding lemma for `sfvContinuousRk4Step`. -/
lemma sfvContinuousRk4Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : E) :
    sfvContinuousRk4Step L dt u = rk4Step (fun _ ↦ L) dt 0 u := by rfl

/-- Exact expansion of `sfvContinuousRk4Step` into the nested four-stage formula of Eq. (16)
(`\label{eq:sfv-rk4}`, `manuscript.tex:244-266`). -/
theorem sfvContinuousRk4Step_eq_nested {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : E) :
    sfvContinuousRk4Step L dt u =
      u + (dt / 6 : ℝ) •
        (L u +
          (2 : ℝ) • L (u + (dt / 2 : ℝ) • L u) +
          (2 : ℝ) • L (u + (dt / 2 : ℝ) • L (u + (dt / 2 : ℝ) • L u)) +
          L (u + dt • L (u + (dt / 2 : ℝ) • L (u + (dt / 2 : ℝ) • L u)))) := by
  rw [sfvContinuousRk4Step_def, rk4Step_eq_add_div_six_smul]
  rfl

/-- Quadrature numerical flux $F_{i\pm 1/2, k} = \sum_{m \in S} f(u(x_{i\pm 1/2}, t_n, y_m); y_m)
\rho(y_m) \beta_m$ at a cell interface (Eqs. (17)–(18),
`manuscript.tex:277-284`). -/
noncomputable def sfvQuadFlux {m Ω : Type*} (S : Finset m) (α : Ω → ℝ) (u_edge : m → ℝ)
    (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) : ℝ :=
  ∑ j ∈ S, buckleyLeverettFlux (α (y j)) (u_edge j) * ρ (y j) * β j

/-- Unfolding lemma for `sfvQuadFlux`. -/
lemma sfvQuadFlux_def {m Ω : Type*} (S : Finset m) (α : Ω → ℝ) (u_edge : m → ℝ)
    (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) :
    sfvQuadFlux S α u_edge y ρ β =
      ∑ j ∈ S, buckleyLeverettFlux (α (y j)) (u_edge j) * ρ (y j) * β j := by rfl

/-- Pointwise evaluation of `sfvQuadFlux`. -/
@[simp, grind =]
lemma sfvQuadFlux_apply {m Ω : Type*} (S : Finset m) (α : Ω → ℝ) (u_edge : m → ℝ)
    (y : m → Ω) (ρ : Ω → ℝ) (β : m → ℝ) :
    sfvQuadFlux S α u_edge y ρ β =
      ∑ j ∈ S, buckleyLeverettFlux (α (y j)) (u_edge j) * ρ (y j) * β j := by rfl

/-- **SFV-Cluster Monte Carlo flux approximation for the Buckley–Leverett problem** (Eq. (23),
`manuscript.tex:323-326`): under Monte Carlo cluster weights
$\rho(y_m) = 1/N$ and $\beta_m = 1$, the quadrature flux Eq. (18) simplifies to
$F_{i\pm 1/2, j} = \frac{1}{N} \sum_{y_m \in \omega_j} f(u(x_{i\pm 1/2}, t_n, y_m); y_m)$. -/
theorem sfvQuadFlux_mcCluster {m Ω : Type*} (S : Finset m) (α : Ω → ℝ) (u_edge : m → ℝ)
    (y : m → Ω) (N : ℕ) :
    sfvQuadFlux S α u_edge y (fun _ ↦ 1 / (N : ℝ)) (fun _ ↦ 1) =
      (1 / (N : ℝ)) * ∑ j ∈ S, buckleyLeverettFlux (α (y j)) (u_edge j) := by
  rw [sfvQuadFlux_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Discrete spatial SFV residual operator
$\mathcal{L}_{i,k}(u) = -\frac{1}{|\Delta x_i| P(\omega_k)} (F_{i+1/2, k} - F_{i-1/2, k})$
(`manuscript.tex:307-310`). -/
noncomputable def sfvDiscreteSpatialOp (dx_i P_k F_right F_left : ℝ) : ℝ :=
  -(1 / (dx_i * P_k)) * (F_right - F_left)

/-- Unfolding lemma for `sfvDiscreteSpatialOp`. -/
lemma sfvDiscreteSpatialOp_def (dx_i P_k F_right F_left : ℝ) :
    sfvDiscreteSpatialOp dx_i P_k F_right F_left =
      -(1 / (dx_i * P_k)) * (F_right - F_left) := by rfl

/-- Pointwise evaluation of `sfvDiscreteSpatialOp`. -/
@[simp, grind =]
lemma sfvDiscreteSpatialOp_apply (dx_i P_k F_right F_left : ℝ) :
    sfvDiscreteSpatialOp dx_i P_k F_right F_left =
      -(1 / (dx_i * P_k)) * (F_right - F_left) := by rfl

/-- Discrete forward Euler SFV conservation equation
$|\Delta x_i| P(\omega_k) \frac{u_{i,k}^{n+1} - u_{i,k}^n}{\Delta t}
  + F_{i+1/2,k}^n - F_{i-1/2,k}^n = 0$ (Eq. (19),
`manuscript.tex:286-289`). -/
def sfvDiscreteEulerBalance (dx_i P_k dt uNext uCurr F_right F_left : ℝ) : Prop :=
  dx_i * P_k * ((uNext - uCurr) / dt) + F_right - F_left = 0

/-- Unfolding lemma for `sfvDiscreteEulerBalance`. -/
lemma sfvDiscreteEulerBalance_def (dx_i P_k dt uNext uCurr F_right F_left : ℝ) :
    sfvDiscreteEulerBalance dx_i P_k dt uNext uCurr F_right F_left =
      (dx_i * P_k * ((uNext - uCurr) / dt) + F_right - F_left = 0) := by rfl

/-- Logical equivalence unfolding `sfvDiscreteEulerBalance`. -/
@[simp, grind =]
lemma sfvDiscreteEulerBalance_iff (dx_i P_k dt uNext uCurr F_right F_left : ℝ) :
    sfvDiscreteEulerBalance dx_i P_k dt uNext uCurr F_right F_left ↔
      dx_i * P_k * ((uNext - uCurr) / dt) + F_right - F_left = 0 := by rfl

/-- Equivalence between the discrete conservation equation (Eq. (19)) and
the explicit update $u_{i,k}^{n+1} = u_{i,k}^n + \Delta t \, \mathcal{L}_{i,k}(u^n)$. -/
theorem sfvDiscreteEulerBalance_iff_update {dx_i P_k dt : ℝ} (hdx : dx_i ≠ 0) (hP : P_k ≠ 0)
    (hdt : dt ≠ 0) (uNext uCurr F_right F_left : ℝ) :
    sfvDiscreteEulerBalance dx_i P_k dt uNext uCurr F_right F_left ↔
      uNext = uCurr + dt * sfvDiscreteSpatialOp dx_i P_k F_right F_left := by
  rw [sfvDiscreteEulerBalance_iff, sfvDiscreteSpatialOp_apply]
  have hprod : dx_i * P_k ≠ 0 := mul_ne_zero hdx hP
  constructor
  · intro h
    have h1 : dx_i * P_k * ((uNext - uCurr) / dt) = -(F_right - F_left) := by linarith
    have h2 : uNext - uCurr = -(1 / (dx_i * P_k)) * (F_right - F_left) * dt := by
      calc uNext - uCurr
          = (dx_i * P_k)⁻¹ * (dx_i * P_k * ((uNext - uCurr) / dt) * dt) := by
            field_simp [hprod, hdt]
        _ = -(1 / (dx_i * P_k)) * (F_right - F_left) * dt := by
            rw [h1]; ring
    linarith
  · intro h
    rw [h]
    field_simp [hprod, hdt]
    ring

/-- **Telescoping discrete mass conservation of the SFV forward Euler scheme** (Eq. (19)):
summing the discrete cell balance over physical cells
$i = 0, \dots, N_x - 1$ telescopes the interior interface fluxes $F_{i+1/2, k}^n$, leaving only the
boundary flux difference $F_{0, k}^n - F_{N_x, k}^n$. -/
theorem sfvDiscreteEuler_mass_conservation (Nx : ℕ) (dx : ℕ → ℝ) (P_k dt : ℝ)
    (uNext uCurr : ℕ → ℝ) (F : ℕ → ℝ)
    (hbal : ∀ i < Nx, sfvDiscreteEulerBalance (dx i) P_k dt (uNext i) (uCurr i) (F (i + 1)) (F i)) :
    ∑ i ∈ Finset.range Nx, dx i * P_k * ((uNext i - uCurr i) / dt) = F 0 - F Nx := by
  have hterm : ∀ i ∈ Finset.range Nx,
      dx i * P_k * ((uNext i - uCurr i) / dt) = F i - F (i + 1) := by
    intro i hi
    have h := (sfvDiscreteEulerBalance_iff _ _ _ _ _ _ _).mp (hbal i (Finset.mem_range.mp hi))
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']

/-- Discrete RK4 SFV update $\bar{u}^{n+1} = \bar{u}^n
  + \frac{\Delta t}{6}(K^{(1)} + 2 K^{(2)} + 2 K^{(3)} + K^{(4)})$ (Eqs. (20)–(21),
  `manuscript.tex:291-310`). -/
noncomputable def sfvDiscreteRk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : E) : E :=
  rk4Step (fun _ ↦ L) dt 0 u

/-- Unfolding lemma for `sfvDiscreteRk4Step`. -/
lemma sfvDiscreteRk4Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : E) :
    sfvDiscreteRk4Step L dt u = rk4Step (fun _ ↦ L) dt 0 u := by rfl

/-- Exact decomposition of the discrete RK4 SFV update (Eqs. (20)–(21),
`manuscript.tex:291-305`) into the four stages
$K^{(1)} = \mathcal{L}(\bar{u}^n)$, $K^{(2)} = \mathcal{L}(\bar{u}^n + \frac{\Delta t}{2} K^{(1)})$,
$K^{(3)} = \mathcal{L}(\bar{u}^n + \frac{\Delta t}{2} K^{(2)})$, and
$K^{(4)} = \mathcal{L}(\bar{u}^n + \Delta t \, K^{(3)})$ from
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`. -/
theorem sfvDiscreteRk4Step_eq_stages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (u : E) :
    let K1 := rk4Stage1 (fun _ ↦ L) 0 u
    let K2 := rk4Stage2 (fun _ ↦ L) dt 0 u
    let K3 := rk4Stage3 (fun _ ↦ L) dt 0 u
    let K4 := rk4Stage4 (fun _ ↦ L) dt 0 u
    K1 = L u ∧
      K2 = L (u + (dt / 2 : ℝ) • K1) ∧
      K3 = L (u + (dt / 2 : ℝ) • K2) ∧
      K4 = L (u + dt • K3) ∧
      sfvDiscreteRk4Step L dt u =
        u + (dt / 6 : ℝ) • (K1 + (2 : ℝ) • K2 + (2 : ℝ) • K3 + K4) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [sfvDiscreteRk4Step_def]
  exact rk4Step_eq_add_div_six_smul (fun _ ↦ L) dt 0 u

end BuckleyLeverett

/-! ## Section 3: $K$-Means Clustering in the Parameter Space -/

section ParameterSpaceKMeans

variable {κ α E : Type*} [NormedAddCommGroup E]

/-- Parameter-space $K$-means clustering objective
$\sum_{k \in C} \sum_{y_m \in C_k} \|y_m - \mu_k\|^2$ (`manuscript.tex:333-336`), defined via
`ProbabilityTheory.partitionWCSS` from `PaperLib.Statistics.Clustering.KMeans`. -/
noncomputable def sfvKMeansObjective (C : Finset α) (K : α → Finset κ) (y : κ → E) (μ : α → E) :
    ℝ :=
  partitionWCSS C K y μ

/-- Unfolding lemma for `sfvKMeansObjective`. -/
lemma sfvKMeansObjective_def (C : Finset α) (K : α → Finset κ) (y : κ → E) (μ : α → E) :
    sfvKMeansObjective C K y μ = partitionWCSS C K y μ := by rfl

/-- Pointwise expansion of `sfvKMeansObjective` as a double sum of squared norms. -/
@[simp, grind =]
lemma sfvKMeansObjective_apply (C : Finset α) (K : α → Finset κ) (y : κ → E) (μ : α → E) :
    sfvKMeansObjective C K y μ = ∑ c ∈ C, ∑ m ∈ K c, ‖y m - μ c‖ ^ 2 := by
  simp [sfvKMeansObjective_def, partitionWCSS_apply, clusterWCSS_apply]

/-- **Step 2 (Assignment) of the parameter-space $K$-means algorithm** (`manuscript.tex:340`):
assigning each parameter sample $y_m$ to a cluster whose centroid is closest in norm monotonically
reduces (or preserves) the $K$-means objective. -/
theorem sfvKMeans_voronoi_le [DecidableEq κ] [DecidableEq α] {S : Finset κ} {C : Finset α}
    {K : α → Finset κ} (hK : IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ m ∈ S, assign m ∈ C) (y : κ → E) (μ : α → E)
    (hvor : ∀ m ∈ S, ∀ c ∈ C, ‖y m - μ (assign m)‖ ≤ ‖y m - μ c‖) :
    sfvKMeansObjective C (voronoiCluster S assign) y μ ≤ sfvKMeansObjective C K y μ :=
  partitionWCSS_voronoiCluster_le hK hassign y μ hvor

variable [InnerProductSpace ℝ E]

/-- **Step 3 (Update) of the parameter-space $K$-means algorithm** (`manuscript.tex:341`):
recalculating each cluster centroid as the sample mean `(K c).centroid ℝ y` minimizes the $K$-means
objective for the current cluster assignment. -/
theorem sfvKMeans_centroid_le (C : Finset α) (K : α → Finset κ) (y : κ → E) (μ : α → E) :
    sfvKMeansObjective C K y (fun c ↦ (K c).centroid ℝ y) ≤ sfvKMeansObjective C K y μ :=
  partitionWCSS_centroid_le C K y μ

/-- **One full iteration (Assignment + Update) of parameter-space $K$-means**
(`manuscript.tex:338-343`): combining nearest-centroid Voronoi assignment with empirical centroid
recalculation monotonically decreases (never increases) the parameter-space $K$-means objective. -/
theorem sfvKMeans_lloydStep_le [DecidableEq κ] [DecidableEq α] {S : Finset κ} {C : Finset α}
    {K : α → Finset κ} (hK : IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ m ∈ S, assign m ∈ C) (y : κ → E) (μ : α → E)
    (hvor : ∀ m ∈ S, ∀ c ∈ C, ‖y m - μ (assign m)‖ ≤ ‖y m - μ c‖) :
    sfvKMeansObjective C (voronoiCluster S assign) y
      (fun c ↦ (voronoiCluster S assign c).centroid ℝ y) ≤ sfvKMeansObjective C K y μ :=
  partitionWCSS_lloydStep_le hK hassign y μ hvor

end ParameterSpaceKMeans

/-! ## Section 5: Test Cases -/

section TestCases

/-- Stochastic initial conditions $z(0; y) = (1, 0.1 y, 0)$ for the Kraichnan–Orszag three-mode
problem with 1D uniform random parameter $y \in [-1, 1]$ (Eq. (24), `manuscript.tex:591-595`). -/
noncomputable def ko1DInit (y : ℝ) : Fin 3 → ℝ :=
  ![1, (1 / 10 : ℝ) * y, 0]

/-- Unfolding lemma for `ko1DInit`. -/
lemma ko1DInit_def (y : ℝ) : ko1DInit y = ![1, (1 / 10 : ℝ) * y, 0] := by rfl

/-- First mode initial condition $z_1(0; y) = 1$ of `ko1DInit`. -/
@[simp, grind =]
lemma ko1DInit_zero (y : ℝ) : ko1DInit y 0 = 1 := by rfl

/-- Second mode initial condition $z_2(0; y) = 0.1 y$ of `ko1DInit`. -/
@[simp, grind =]
lemma ko1DInit_one (y : ℝ) : ko1DInit y 1 = (1 / 10 : ℝ) * y := by rfl

/-- Third mode initial condition $z_3(0; y) = 0$ of `ko1DInit`. -/
@[simp, grind =]
lemma ko1DInit_two (y : ℝ) : ko1DInit y 2 = 0 := by rfl

/-- Discontinuous probability density function $f(y_1)$ on $[-1, 1]$ with normalization constant
$M = 11$ for the 2D Kraichnan–Orszag test case (Eq. (25),
`manuscript.tex:624-634`). -/
noncomputable def ko2DPdf (y₁ : ℝ) : ℝ :=
  if y₁ ∈ Set.Icc (-1 : ℝ) 0 then
    ((1 + Real.cos (Real.pi * y₁)) / 2) / 11
  else if y₁ ∈ Set.Ioc (0 : ℝ) 1 then
    (10 + (1 + Real.cos (Real.pi * y₁)) / 2) / 11
  else
    0

/-- Unfolding lemma for `ko2DPdf`. -/
lemma ko2DPdf_def (y₁ : ℝ) :
    ko2DPdf y₁ =
      if y₁ ∈ Set.Icc (-1 : ℝ) 0 then
        ((1 + Real.cos (Real.pi * y₁)) / 2) / 11
      else if y₁ ∈ Set.Ioc (0 : ℝ) 1 then
        (10 + (1 + Real.cos (Real.pi * y₁)) / 2) / 11
      else
        0 := by rfl

/-- Evaluation of `ko2DPdf` on $[-1, 0]$. -/
@[simp, grind =]
lemma ko2DPdf_of_mem_Icc {y₁ : ℝ} (hy : y₁ ∈ Set.Icc (-1 : ℝ) 0) :
    ko2DPdf y₁ = ((1 + Real.cos (Real.pi * y₁)) / 2) / 11 := by
  simp [ko2DPdf_def, hy]

/-- Evaluation of `ko2DPdf` on $(0, 1]$. -/
@[simp, grind =]
lemma ko2DPdf_of_mem_Ioc {y₁ : ℝ} (hy : y₁ ∈ Set.Ioc (0 : ℝ) 1) :
    ko2DPdf y₁ = (10 + (1 + Real.cos (Real.pi * y₁)) / 2) / 11 := by
  have hnot : y₁ ∉ Set.Icc (-1 : ℝ) 0 := fun h ↦ not_le.mpr hy.1 h.2
  simp [ko2DPdf_def, hnot, hy]

/-- Nonnegativity $f(y_1) \ge 0$ of the discontinuous probability density function in Eq. (25)
(`\label{pdf}`, `manuscript.tex:626-634`) for all $y_1 \in \mathbb{R}$. -/
theorem ko2DPdf_nonneg (y₁ : ℝ) : 0 ≤ ko2DPdf y₁ := by
  rw [ko2DPdf_def]
  have hcos : -1 ≤ Real.cos (Real.pi * y₁) := Real.neg_one_le_cos (Real.pi * y₁)
  split_ifs
  · linarith
  · linarith
  · exact le_rfl

/-- At the discontinuity point $y_1 = 0$, the right-branch formula exceeds the left-branch value
`ko2DPdf 0 = 1 / 11` by the exact jump $10 / 11$ (`manuscript.tex:624-634`). -/
theorem ko2DPdf_jump_right_sub_left :
    ((10 + (1 + Real.cos (Real.pi * 0)) / 2) / 11) - ko2DPdf 0 = 10 / 11 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  rw [ko2DPdf_of_mem_Icc h0, mul_zero, Real.cos_zero]
  norm_num

private lemma hasDerivAt_ko2DAntideriv_left (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t + Real.sin (Real.pi * t) / Real.pi) / 22)
      (((1 + Real.cos (Real.pi * y)) / 2) / 11) y := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi y := by
    have h := (hasDerivAt_id' y).const_mul Real.pi
    exact h.congr_deriv (mul_one _)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * y) * Real.pi) y := hlin.sin
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / Real.pi)
      (Real.cos (Real.pi * y)) y := by
    have h := hsin.div_const Real.pi
    exact h.congr_deriv (mul_div_cancel_right₀ _ hpi)
  have hsum := ((hasDerivAt_id' y).add hdiv).div_const 22
  exact hsum.congr_deriv (by ring)

private lemma hasDerivAt_ko2DAntideriv_right (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (21 * t + Real.sin (Real.pi * t) / Real.pi) / 22)
      ((10 + (1 + Real.cos (Real.pi * y)) / 2) / 11) y := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hpilin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi y := by
    have h := (hasDerivAt_id' y).const_mul Real.pi
    exact h.congr_deriv (mul_one _)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * y) * Real.pi) y := hpilin.sin
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / Real.pi)
      (Real.cos (Real.pi * y)) y := by
    have h := hsin.div_const Real.pi
    exact h.congr_deriv (mul_div_cancel_right₀ _ hpi)
  have hlin : HasDerivAt (fun t : ℝ ↦ 21 * t) 21 y := by
    have h := (hasDerivAt_id' y).const_mul (21 : ℝ)
    exact h.congr_deriv (mul_one _)
  have hsum := (hlin.add hdiv).div_const 22
  exact hsum.congr_deriv (by ring)

/-- **Exact normalization of the discontinuous 2D Kraichnan–Orszag density with $M = 11$**
(Eq. (25), `manuscript.tex:624-634`): the integral of $f(y_1)$ over $[-1, 0]$ is
$1 / 22$ and over $[0, 1]$ is $21 / 22$, summing to $1$. -/
theorem intervalIntegral_ko2DPdf_eq_one :
    (∫ y in (-1 : ℝ)..0, ko2DPdf y) + (∫ y in (0 : ℝ)..1, ko2DPdf y) = 1 := by
  have hleft_congr :
      (∫ y in (-1 : ℝ)..0, ko2DPdf y) =
        ∫ y in (-1 : ℝ)..0, ((1 + Real.cos (Real.pi * y)) / 2) / 11 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
    exact ko2DPdf_of_mem_Icc ⟨hy.1.le, hy.2⟩
  have hright_congr :
      (∫ y in (0 : ℝ)..1, ko2DPdf y) =
        ∫ y in (0 : ℝ)..1, (10 + (1 + Real.cos (Real.pi * y)) / 2) / 11 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact ko2DPdf_of_mem_Ioc hy
  have hcont_left : Continuous fun y : ℝ ↦ ((1 + Real.cos (Real.pi * y)) / 2) / 11 := by
    fun_prop
  have hcont_right : Continuous fun y : ℝ ↦ (10 + (1 + Real.cos (Real.pi * y)) / 2) / 11 := by
    fun_prop
  have hint_left :
      ∫ y in (-1 : ℝ)..0, ((1 + Real.cos (Real.pi * y)) / 2) / 11 = 1 / 22 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_ko2DAntideriv_left y) (hcont_left.intervalIntegrable _ _)]
    norm_num
  have hint_right :
      ∫ y in (0 : ℝ)..1, (10 + (1 + Real.cos (Real.pi * y)) / 2) / 11 = 21 / 22 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_ko2DAntideriv_right y) (hcont_right.intervalIntegrable _ _)]
    norm_num
  rw [hleft_congr, hright_congr, hint_left, hint_right]
  norm_num

/-- **Combined normalization $\int_{-1}^1 f(y_1) \, dy_1 = 1$ of the discontinuous 2D
Kraichnan–Orszag density** (Eq. (25), `manuscript.tex:624-634`). -/
theorem intervalIntegral_ko2DPdf_full_eq_one :
    ∫ y in (-1 : ℝ)..1, ko2DPdf y = 1 := by
  have hcont_left : Continuous fun y : ℝ ↦ ((1 + Real.cos (Real.pi * y)) / 2) / 11 := by
    fun_prop
  have hcont_right : Continuous fun y : ℝ ↦ (10 + (1 + Real.cos (Real.pi * y)) / 2) / 11 := by
    fun_prop
  have hint_left : IntervalIntegrable ko2DPdf volume (-1 : ℝ) 0 := by
    refine (hcont_left.intervalIntegrable (-1) 0).congr fun y hy ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
    exact (ko2DPdf_of_mem_Icc ⟨hy.1.le, hy.2⟩).symm
  have hint_right : IntervalIntegrable ko2DPdf volume (0 : ℝ) 1 := by
    refine (hcont_right.intervalIntegrable 0 1).congr fun y hy ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact (ko2DPdf_of_mem_Ioc hy).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  exact intervalIntegral_ko2DPdf_eq_one

/-- Stochastic initial conditions $z(0; y_1, y_2) = (1, 0.1 y_1, y_2)$ for the Kraichnan–Orszag
three-mode problem with 2D random parameters (Eq. (26), `manuscript.tex:636-639`). -/
noncomputable def ko2DInit (y₁ y₂ : ℝ) : Fin 3 → ℝ :=
  ![1, (1 / 10 : ℝ) * y₁, y₂]

/-- Unfolding lemma for `ko2DInit`. -/
lemma ko2DInit_def (y₁ y₂ : ℝ) : ko2DInit y₁ y₂ = ![1, (1 / 10 : ℝ) * y₁, y₂] := by rfl

/-- First mode initial condition $z_1(0; y_1, y_2) = 1$ of `ko2DInit`. -/
@[simp, grind =]
lemma ko2DInit_zero (y₁ y₂ : ℝ) : ko2DInit y₁ y₂ 0 = 1 := by rfl

/-- Second mode initial condition $z_2(0; y_1, y_2) = 0.1 y_1$ of `ko2DInit`. -/
@[simp, grind =]
lemma ko2DInit_one (y₁ y₂ : ℝ) : ko2DInit y₁ y₂ 1 = (1 / 10 : ℝ) * y₁ := by rfl

/-- Third mode initial condition $z_3(0; y_1, y_2) = y_2$ of `ko2DInit`. -/
@[simp, grind =]
lemma ko2DInit_two (y₁ y₂ : ℝ) : ko2DInit y₁ y₂ 2 = y₂ := by rfl

/-- Predicate specifying that a 5D parameter vector $y \in \mathbb{R}^5$ belongs to the product
support $[0, 0.15] \times [0.25, 0.55] \times [0.65, 0.75] \times [0.85, 1.05] \times [1.15, 1.55]$
of the 5D Buckley–Leverett test case (`manuscript.tex:688-690`). -/
def MemBl5DSupport (y : Fin 5 → ℝ) : Prop :=
  y 0 ∈ Set.Icc (0 : ℝ) (15 / 100) ∧
    y 1 ∈ Set.Icc (25 / 100 : ℝ) (55 / 100) ∧
    y 2 ∈ Set.Icc (65 / 100 : ℝ) (75 / 100) ∧
    y 3 ∈ Set.Icc (85 / 100 : ℝ) (105 / 100) ∧
    y 4 ∈ Set.Icc (115 / 100 : ℝ) (155 / 100)

/-- Unfolding lemma for `MemBl5DSupport`. -/
lemma memBl5DSupport_def (y : Fin 5 → ℝ) :
    MemBl5DSupport y =
      (y 0 ∈ Set.Icc (0 : ℝ) (15 / 100) ∧
        y 1 ∈ Set.Icc (25 / 100 : ℝ) (55 / 100) ∧
        y 2 ∈ Set.Icc (65 / 100 : ℝ) (75 / 100) ∧
        y 3 ∈ Set.Icc (85 / 100 : ℝ) (105 / 100) ∧
        y 4 ∈ Set.Icc (115 / 100 : ℝ) (155 / 100)) := by rfl

/-- Logical equivalence unfolding `MemBl5DSupport`. -/
@[simp, grind =]
lemma memBl5DSupport_iff (y : Fin 5 → ℝ) :
    MemBl5DSupport y ↔
      y 0 ∈ Set.Icc (0 : ℝ) (15 / 100) ∧
        y 1 ∈ Set.Icc (25 / 100 : ℝ) (55 / 100) ∧
        y 2 ∈ Set.Icc (65 / 100 : ℝ) (75 / 100) ∧
        y 3 ∈ Set.Icc (85 / 100 : ℝ) (105 / 100) ∧
        y 4 ∈ Set.Icc (115 / 100 : ℝ) (155 / 100) := by rfl

/-- Piecewise-constant random parameter $\alpha(x, y)$ over the five uniform segments
$[0, 6/5)$, $[6/5, 12/5)$, $[12/5, 18/5)$, $[18/5, 24/5)$, and $[24/5, 6]$ of the physical domain
$x \in [0, 6]$ for the 5D Buckley–Leverett test case (`manuscript.tex:688-690`). -/
noncomputable def bl5DAlpha (y : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  if x < 6 / 5 then y 0
  else if x < 12 / 5 then y 1
  else if x < 18 / 5 then y 2
  else if x < 24 / 5 then y 3
  else y 4

/-- Unfolding lemma for `bl5DAlpha`. -/
lemma bl5DAlpha_def (y : Fin 5 → ℝ) (x : ℝ) :
    bl5DAlpha y x =
      if x < 6 / 5 then y 0
      else if x < 12 / 5 then y 1
      else if x < 18 / 5 then y 2
      else if x < 24 / 5 then y 3
      else y 4 := by rfl

/-- Nonnegativity of the 5D piecewise Buckley–Leverett random parameter $\alpha(x, y)$ across the
entire physical domain $x \in \mathbb{R}$ for every parameter vector $y$ in the 5D support box
(`manuscript.tex:688-690`). -/
theorem bl5DAlpha_nonneg {y : Fin 5 → ℝ} (hy : MemBl5DSupport y) (x : ℝ) :
    0 ≤ bl5DAlpha y x := by
  rcases hy with ⟨h0, h1, h2, h3, h4⟩
  rw [bl5DAlpha_def]
  split_ifs <;> linarith [h0.1, h1.1, h2.1, h3.1, h4.1]

/-- Strict positivity of the 5D piecewise Buckley–Leverett random parameter $\alpha(x, y) > 0$ on
$x \ge 6 / 5$ for every parameter vector $y$ in the 5D support box (`manuscript.tex:688-690`). -/
theorem bl5DAlpha_pos {y : Fin 5 → ℝ} (hy : MemBl5DSupport y) {x : ℝ} (hx : 6 / 5 ≤ x) :
    0 < bl5DAlpha y x := by
  rcases hy with ⟨_, h1, h2, h3, h4⟩
  rw [bl5DAlpha_def]
  split_ifs with hlt0
  · linarith
  · linarith [h1.1]
  · linarith [h2.1]
  · linarith [h3.1]
  · linarith [h4.1]

end TestCases

end Papers.arxiv_2510_12109
