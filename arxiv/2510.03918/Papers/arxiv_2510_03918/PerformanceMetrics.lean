module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. Taylor, "Convex Pollution Control
   of Wastewater Treatment Systems", arXiv:2510.03918, https://arxiv.org/abs/2510.03918.
   Original paper copyright (c) 2025 Joshua A. Taylor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2510_03918.SewerNetwork
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Sewer Network Performance Metrics, Convexity, and Conic Epigraph Reformulations

This module formalizes the wastewater-control performance metrics of Section 2.5 and the
linearized pollutant-release objective of Section 3.1.2 for discrete-time sewer-network MPC over a
finite integer horizon `N : Finset ℤ`:

1. **Performance metrics and linearized pollutant release**: definitions, unfolding equations,
   zero evaluations, and nonnegativity of `floodingMetric`, `csoMetric`,
   `exactPollutantReleaseMetric`, `linearPollutantReleaseMetric`, `regulationViolationMetric`,
   `actuationSlopeMetric`, `actuationCurvatureMetric`, `microbialGrowthMetric`,
   `finalVolumeMetric`, `totalVolumeMetric`, `balancedUtilizationMetric`, and
   `balancedOutflowMetric`.
2. **Exactness, bilinear nonconvexity, and convexity/continuity**: exactness of
   `linearPollutantReleaseMetric` on `N × net.plants`, failure of both joint convexity and joint
   concavity of `exactPollutantReleaseMetric` on the nonnegative orthant, convexity on `Set.univ`
   and continuity of all linear and quadratic metrics, and convexity and linear epigraph
   equivalence of `regulationViolationMetric`.
3. **Rotated and Lorentz second-order cone epigraph reformulations**: finite sum-of-squares
   equivalence `sq_sum_le_iff_mem_rotatedSecondOrderCone` and Lorentz cone transfer
   `sq_sum_le_iff_mem_secondOrderCone` via `ProperCone.rotatedSecondOrderEquiv`, instantiated for
   `actuationSlopeMetric`, `actuationCurvatureMetric`, `balancedUtilizationMetric`, and
   `balancedOutflowMetric`.
4. **Zero-variance characterizations and combined MPC objectives**: vanishing characterizations for
   `balancedUtilizationMetric` and `balancedOutflowMetric`, `ObjectiveWeights`,
   `mpcTotalObjective` (for `FC`), `flowTotalObjective` (for `F`), joint convexity and continuity
   theorems, and concrete non-degenerate evaluations on `sampleThreeTankNetwork`.

## Main declarations

* **Metrics**: `floodingMetric`, `csoMetric`, `exactPollutantReleaseMetric`,
  `linearPollutantReleaseMetric`, `regulationViolationMetric`, `actuationSlopeMetric`,
  `actuationCurvatureMetric`, `microbialGrowthMetric`, `finalVolumeMetric`,
  `totalVolumeMetric`, `balancedUtilizationMetric`, `balancedOutflowMetric`.
* **Exactness & nonconvexity**: `linearPollutantReleaseMetric_eq_exactPollutantReleaseMetric`,
  `not_convexOn_exactPollutantReleaseMetric`, `not_concaveOn_exactPollutantReleaseMetric`.
* **Convexity & continuity**: `convexOn_*` and `continuous_*` for all 10 convex metrics, plus
  `concaveOn_microbialGrowthMetric` and `regulationViolationMetric_le_iff_exists`.
* **Second-order cone epigraphs**: `sq_sum_le_iff_mem_rotatedSecondOrderCone`,
  `sq_sum_le_iff_mem_secondOrderCone`, and specializations for `actuationSlopeMetric`,
  `actuationCurvatureMetric`, `balancedUtilizationMetric`, and `balancedOutflowMetric`.
* **Zero-variance & MPC objectives**: `balancedUtilizationMetric_eq_zero_iff`,
  `balancedOutflowMetric_eq_zero_iff`, `ObjectiveWeights`, `flowTotalObjective`,
  `mpcTotalObjective`, `convexOn_flowTotalObjective`, `convexOn_mpcTotalObjective`,
  `sampleThreeTankNetwork_flowTotalObjective_eval`,
  `sampleThreeTankNetwork_mpcTotalObjective_eval`.

## Source correspondence

Formalizes Section 2.5, Eq. in Section 3.1.2,
and objective structure from Sections 3.1.3, 3.2, and 4 of
`PollutionControlTCST.tex`.

## Formalization Notes

* In `\label{sec:metrics}` (Microbial growth), the source writes
  `w_{\mathrm{MG}}^{\top}\sum_{n\in\mathcal{N}}\sum_{i\in\mathcal{T}}\bar{V}_i(n) T(n)`,
  attaching `(n)` to the constant operating volume `\bar{V}_i` and omitting subscript `i` on
  `T_i(n)`. Consistent with `\label{sec:sewer}` and `\label{eq:Tphi}`, `microbialGrowthMetric`
  uses `net.plantVol i * T n i k`.
* In `\label{sec:metrics}` (Final and total volume), `\sum_{i\in\mathcal{S}\notin\mathcal{T}}
  V_i(\tau)` is a typographical slip for `\mathcal{S}\setminus\mathcal{T}` (`net.nonPlantTanks`),
  matching `\label{dVdt}`.
* In `\label{sec:metrics}` (Balanced plant utilization and outflow), inner summation indices `i`
  and `n` shadow outer summation indices, and `\tau` denotes `|\mathcal{N}|`; we rename inner
  indices to `j` and `l`, write `(N.card : ℝ)`, and guard divisions by `net.plantFlowMax i` and
  `N.card` with positivity and nonemptiness hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2510_03918

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_eval₂ {α β γ : Type*} [TopologicalSpace γ]
    (a : α) (b : β) : Continuous (fun f : α → β → γ ↦ f a b) :=
  (continuous_apply b).comp (continuous_apply a)

private lemma continuous_eval₃ {α β γ δ : Type*} [TopologicalSpace δ]
    (a : α) (b : β) (c : γ) : Continuous (fun f : α → β → γ → δ ↦ f a b c) :=
  (continuous_apply c).comp ((continuous_apply b).comp (continuous_apply a))

private lemma convexOn_linear_fn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ c : ℝ, ∀ x, f (c • x) = c * f x) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  rw [hadd, hsmul, hsmul, smul_eq_mul, smul_eq_mul]

private lemma convexOn_sum_sq_fn {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (L : ι → E → ℝ)
    (hadd : ∀ j x y, L j (x + y) = L j x + L j y)
    (hsmul : ∀ j, ∀ c : ℝ, ∀ x, L j (c • x) = c * L j x) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ j ∈ s, (L j x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hadd j, hsmul j, hsmul j]
  have hdiff :
      a * (L j x) ^ 2 + b * (L j y) ^ 2 - (a * L j x + b * L j y) ^ 2 =
        a * b * (L j x - L j y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L j x - L j y))]

/-! ### 1. Performance Metrics and Linearized Pollutant Release -/

section Metrics

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Flooding metric `\delta \sum_{n \in \mathcal{N}} \sum_{i \in \mathcal{V}} Q_i^{\mathrm{F}}(n)`
measuring total wastewater lost to flooding at virtual tanks over horizon `N`. -/
def floodingMetric (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) (qF : ℤ → S → ℝ) : ℝ :=
  δ * ∑ n ∈ N, ∑ i ∈ net.virtualTanks, qF n i

/-- Unfolding equation for `floodingMetric`. -/
theorem floodingMetric_def (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) (qF : ℤ → S → ℝ) :
    floodingMetric net N δ qF = δ * ∑ n ∈ N, ∑ i ∈ net.virtualTanks, qF n i := rfl

@[simp, grind =] theorem floodingMetric_zero (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) :
    floodingMetric net N δ 0 = 0 := by simp [floodingMetric]

/-- Nonnegativity of `floodingMetric` for `0 ≤ δ` and nonnegative virtual-tank flood flows. -/
theorem floodingMetric_nonneg {net : SewerNetwork S} {N : Finset ℤ} {δ : ℝ} {qF : ℤ → S → ℝ}
    (hδ : 0 ≤ δ) (hqF : ∀ n ∈ N, ∀ i ∈ net.virtualTanks, 0 ≤ qF n i) :
    0 ≤ floodingMetric net N δ qF :=
  mul_nonneg hδ (Finset.sum_nonneg fun n hn ↦ Finset.sum_nonneg fun i hi ↦ hqF n hn i hi)

/-- Combined sewer overflow (CSO) metric `\sum_{n \in \mathcal{N}} \sum_{i \in \mathcal{T}}
Q_i^{\mathrm{CSO}}(n)`. -/
def csoMetric (net : SewerNetwork S) (N : Finset ℤ) (qCSO : ℤ → S → ℝ) : ℝ :=
  ∑ n ∈ N, ∑ i ∈ net.plants, qCSO n i

/-- Unfolding equation for `csoMetric`. -/
theorem csoMetric_def (net : SewerNetwork S) (N : Finset ℤ) (qCSO : ℤ → S → ℝ) :
    csoMetric net N qCSO = ∑ n ∈ N, ∑ i ∈ net.plants, qCSO n i := rfl

@[simp, grind =] theorem csoMetric_zero (net : SewerNetwork S) (N : Finset ℤ) :
    csoMetric net N 0 = 0 := by simp [csoMetric]

/-- Nonnegativity of `csoMetric` when CSO flows are nonnegative on `N × net.plants`. -/
theorem csoMetric_nonneg {net : SewerNetwork S} {N : Finset ℤ} {qCSO : ℤ → S → ℝ}
    (hqCSO : ∀ n ∈ N, ∀ i ∈ net.plants, 0 ≤ qCSO n i) : 0 ≤ csoMetric net N qCSO :=
  Finset.sum_nonneg fun n hn ↦ Finset.sum_nonneg fun i hi ↦ hqCSO n hn i hi

/-- Exact bilinear pollutant release metric `w_{\mathrm{PR}}^{\top} \sum_{n \in \mathcal{N}}
\sum_{i \in \mathcal{T}} Q_i^{\mathrm{out}}(n) \xi_i(n)`. -/
def exactPollutantReleaseMetric {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) (qOut : ℤ → S → ℝ) (ξ : ℤ → S → Fin m → ℝ) : ℝ :=
  ∑ c : Fin m, wPR c * ∑ n ∈ N, ∑ i ∈ net.plants, qOut n i * ξ n i c

/-- Unfolding equation for `exactPollutantReleaseMetric`. -/
theorem exactPollutantReleaseMetric_def {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) (qOut : ℤ → S → ℝ) (ξ : ℤ → S → Fin m → ℝ) :
    exactPollutantReleaseMetric net N wPR qOut ξ =
      ∑ c : Fin m, wPR c * ∑ n ∈ N, ∑ i ∈ net.plants, qOut n i * ξ n i c := rfl

@[simp, grind =] theorem exactPollutantReleaseMetric_zero_qOut {m : ℕ}
    (net : SewerNetwork S) (N : Finset ℤ) (wPR : Fin m → ℝ) (ξ : ℤ → S → Fin m → ℝ) :
    exactPollutantReleaseMetric net N wPR 0 ξ = 0 := by simp [exactPollutantReleaseMetric]

@[simp, grind =] theorem exactPollutantReleaseMetric_zero_conc {m : ℕ}
    (net : SewerNetwork S) (N : Finset ℤ) (wPR : Fin m → ℝ) (qOut : ℤ → S → ℝ) :
    exactPollutantReleaseMetric net N wPR qOut 0 = 0 := by simp [exactPollutantReleaseMetric]

/-- Nonnegativity of `exactPollutantReleaseMetric` under nonnegative weights, flows, and
concentrations. -/
theorem exactPollutantReleaseMetric_nonneg {m : ℕ} {net : SewerNetwork S} {N : Finset ℤ}
    {wPR : Fin m → ℝ} {qOut : ℤ → S → ℝ} {ξ : ℤ → S → Fin m → ℝ}
    (hw : ∀ c, 0 ≤ wPR c) (hqOut : ∀ n ∈ N, ∀ i ∈ net.plants, 0 ≤ qOut n i)
    (hξ : ∀ n ∈ N, ∀ i ∈ net.plants, ∀ c, 0 ≤ ξ n i c) :
    0 ≤ exactPollutantReleaseMetric net N wPR qOut ξ :=
  Finset.sum_nonneg fun c _ ↦ mul_nonneg (hw c) (Finset.sum_nonneg fun n hn ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hqOut n hn i hi) (hξ n hn i hi c))

/-- Linearized pollutant release objective `w_{\mathrm{PR}}^{\top} \sum_{n \in \mathcal{N}}
\sum_{i \in \mathcal{T}} Q_i^{\mathrm{out}}(n) \hat{\xi}_i(n)` using nominal concentration
estimates `\hat{\xi}_i(n)`. -/
def linearPollutantReleaseMetric {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) (qOut : ℤ → S → ℝ) (ξHat : ℤ → S → Fin m → ℝ) : ℝ :=
  ∑ c : Fin m, wPR c * ∑ n ∈ N, ∑ i ∈ net.plants, qOut n i * ξHat n i c

/-- Unfolding equation for `linearPollutantReleaseMetric`. -/
theorem linearPollutantReleaseMetric_def {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) (qOut : ℤ → S → ℝ) (ξHat : ℤ → S → Fin m → ℝ) :
    linearPollutantReleaseMetric net N wPR qOut ξHat =
      ∑ c : Fin m, wPR c * ∑ n ∈ N, ∑ i ∈ net.plants, qOut n i * ξHat n i c := rfl

@[simp, grind =] theorem linearPollutantReleaseMetric_zero_qOut {m : ℕ}
    (net : SewerNetwork S) (N : Finset ℤ) (wPR : Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ) :
    linearPollutantReleaseMetric net N wPR 0 ξHat = 0 := by simp [linearPollutantReleaseMetric]

/-- Nonnegativity of `linearPollutantReleaseMetric` under nonnegative weights, flows, and
estimated concentrations. -/
theorem linearPollutantReleaseMetric_nonneg {m : ℕ} {net : SewerNetwork S} {N : Finset ℤ}
    {wPR : Fin m → ℝ} {qOut : ℤ → S → ℝ} {ξHat : ℤ → S → Fin m → ℝ}
    (hw : ∀ c, 0 ≤ wPR c) (hqOut : ∀ n ∈ N, ∀ i ∈ net.plants, 0 ≤ qOut n i)
    (hξHat : ∀ n ∈ N, ∀ i ∈ net.plants, ∀ c, 0 ≤ ξHat n i c) :
    0 ≤ linearPollutantReleaseMetric net N wPR qOut ξHat :=
  Finset.sum_nonneg fun c _ ↦ mul_nonneg (hw c) (Finset.sum_nonneg fun n hn ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hqOut n hn i hi) (hξHat n hn i hi c))

/-- Regulation violation metric `w_{\mathrm{RV}}^{\top} \sum_{n \in \mathcal{N}}
\sum_{i \in \mathcal{T}} \max(\xi_i(n) - \xi_i^{\max}, 0)`. -/
def regulationViolationMetric {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wRV : Fin m → ℝ) (ξMax : S → Fin m → ℝ) (ξ : ℤ → S → Fin m → ℝ) : ℝ :=
  ∑ c : Fin m, wRV c * ∑ n ∈ N, ∑ i ∈ net.plants, max (ξ n i c - ξMax i c) 0

/-- Unfolding equation for `regulationViolationMetric`. -/
theorem regulationViolationMetric_def {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wRV : Fin m → ℝ) (ξMax : S → Fin m → ℝ) (ξ : ℤ → S → Fin m → ℝ) :
    regulationViolationMetric net N wRV ξMax ξ =
      ∑ c : Fin m, wRV c * ∑ n ∈ N, ∑ i ∈ net.plants, max (ξ n i c - ξMax i c) 0 := rfl

/-- Nonnegativity of `regulationViolationMetric` under nonnegative weights `wRV`. -/
theorem regulationViolationMetric_nonneg {m : ℕ} {net : SewerNetwork S} {N : Finset ℤ}
    {wRV : Fin m → ℝ} (hw : ∀ c, 0 ≤ wRV c) (ξMax : S → Fin m → ℝ) (ξ : ℤ → S → Fin m → ℝ) :
    0 ≤ regulationViolationMetric net N wRV ξMax ξ :=
  Finset.sum_nonneg fun c _ ↦ mul_nonneg (hw c) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- `regulationViolationMetric` vanishes when `ξ n i c ≤ ξMax i c` across `N × net.plants`. -/
theorem regulationViolationMetric_eq_zero_of_le {m : ℕ} {net : SewerNetwork S} {N : Finset ℤ}
    (wRV : Fin m → ℝ) {ξMax : S → Fin m → ℝ} {ξ : ℤ → S → Fin m → ℝ}
    (hle : ∀ n ∈ N, ∀ i ∈ net.plants, ∀ c, ξ n i c ≤ ξMax i c) :
    regulationViolationMetric net N wRV ξMax ξ = 0 := by
  rw [regulationViolationMetric_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun i hi ↦
    max_eq_right (sub_nonpos.mpr (hle n hn i hi c)), mul_zero]

/-- Characterization of zero regulation violation under strictly positive weights `0 < wRV c`. -/
theorem regulationViolationMetric_eq_zero_iff {m : ℕ} {net : SewerNetwork S} {N : Finset ℤ}
    {wRV : Fin m → ℝ} (hw : ∀ c, 0 < wRV c) (ξMax : S → Fin m → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) :
    regulationViolationMetric net N wRV ξMax ξ = 0 ↔
      ∀ n ∈ N, ∀ i ∈ net.plants, ∀ c, ξ n i c ≤ ξMax i c := by
  refine ⟨fun h0 n hn i hi c ↦ ?_, regulationViolationMetric_eq_zero_of_le wRV⟩
  rw [regulationViolationMetric_def, Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦
    mul_nonneg (hw c').le (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)] at h0
  have hsum0 := (mul_eq_zero.mp (h0 c (Finset.mem_univ c))).resolve_left (hw c).ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _] at hsum0
  have hn0 := hsum0 n hn
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ _] at hn0
  exact sub_nonpos.mp (le_trans (le_max_left _ _) (hn0 i hi).le)

/-- Actuation slope metric `\sum_{n \in \mathcal{N}} \sum_{e \in \mathcal{A}} (Q_e(n) -
Q_e(n - 1))^2`. -/
def actuationSlopeMetric (net : SewerNetwork S) (N : Finset ℤ) (qPipe : ℤ → S × S → ℝ) : ℝ :=
  ∑ n ∈ N, ∑ e ∈ net.actuators, (qPipe n e - qPipe (n - 1) e) ^ 2

/-- Unfolding equation for `actuationSlopeMetric`. -/
theorem actuationSlopeMetric_def (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) :
    actuationSlopeMetric net N qPipe =
      ∑ n ∈ N, ∑ e ∈ net.actuators, (qPipe n e - qPipe (n - 1) e) ^ 2 := rfl

@[simp, grind =] theorem actuationSlopeMetric_zero (net : SewerNetwork S) (N : Finset ℤ) :
    actuationSlopeMetric net N 0 = 0 := by simp [actuationSlopeMetric]

/-- Nonnegativity of `actuationSlopeMetric`. -/
theorem actuationSlopeMetric_nonneg (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) : 0 ≤ actuationSlopeMetric net N qPipe :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Actuation curvature metric `\sum_{n \in \mathcal{N}} \sum_{e \in \mathcal{A}} (Q_e(n) -
2 Q_e(n - 1) + Q_e(n - 2))^2`. -/
def actuationCurvatureMetric (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) : ℝ :=
  ∑ n ∈ N, ∑ e ∈ net.actuators, (qPipe n e - 2 * qPipe (n - 1) e + qPipe (n - 2) e) ^ 2

/-- Unfolding equation for `actuationCurvatureMetric`. -/
theorem actuationCurvatureMetric_def (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) :
    actuationCurvatureMetric net N qPipe =
      ∑ n ∈ N, ∑ e ∈ net.actuators, (qPipe n e - 2 * qPipe (n - 1) e + qPipe (n - 2) e) ^ 2 :=
  rfl

@[simp, grind =] theorem actuationCurvatureMetric_zero (net : SewerNetwork S) (N : Finset ℤ) :
    actuationCurvatureMetric net N 0 = 0 := by simp [actuationCurvatureMetric]

/-- Nonnegativity of `actuationCurvatureMetric`. -/
theorem actuationCurvatureMetric_nonneg (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) : 0 ≤ actuationCurvatureMetric net N qPipe :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Microbial growth metric `w_{\mathrm{MG}}^{\top} \sum_{n \in \mathcal{N}}
\sum_{i \in \mathcal{T}} \bar{V}_i T_i(n)`. -/
def microbialGrowthMetric {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wMG : Fin r → ℝ) (T : ℤ → S → Fin r → ℝ) : ℝ :=
  ∑ k : Fin r, wMG k * ∑ n ∈ N, ∑ i ∈ net.plants, net.plantVol i * T n i k

/-- Unfolding equation for `microbialGrowthMetric`. -/
theorem microbialGrowthMetric_def {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wMG : Fin r → ℝ) (T : ℤ → S → Fin r → ℝ) :
    microbialGrowthMetric net N wMG T =
      ∑ k : Fin r, wMG k * ∑ n ∈ N, ∑ i ∈ net.plants, net.plantVol i * T n i k := rfl

@[simp, grind =] theorem microbialGrowthMetric_zero {r : ℕ} (net : SewerNetwork S)
    (N : Finset ℤ) (wMG : Fin r → ℝ) :
    microbialGrowthMetric net N wMG 0 = 0 := by simp [microbialGrowthMetric]

/-- Nonnegativity of `microbialGrowthMetric` under nonnegative `wMG` and reaction rates `T`. -/
theorem microbialGrowthMetric_nonneg {r : ℕ} {net : SewerNetwork S} {N : Finset ℤ}
    {wMG : Fin r → ℝ} {T : ℤ → S → Fin r → ℝ}
    (hw : ∀ k, 0 ≤ wMG k) (hT : ∀ n ∈ N, ∀ i ∈ net.plants, ∀ k, 0 ≤ T n i k) :
    0 ≤ microbialGrowthMetric net N wMG T :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (Finset.sum_nonneg fun n hn ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (net.plantVol_pos i hi).le (hT n hn i hi k))

/-- Final non-plant storage volume metric `\sum_{i \in \mathcal{S} \setminus \mathcal{T}}
V_i(\tau)` at terminal time index `tLast`. -/
def finalVolumeMetric (net : SewerNetwork S) (tLast : ℤ) (V : ℤ → S → ℝ) : ℝ :=
  ∑ i ∈ net.nonPlantTanks, V tLast i

/-- Unfolding equation for `finalVolumeMetric`. -/
theorem finalVolumeMetric_def (net : SewerNetwork S) (tLast : ℤ) (V : ℤ → S → ℝ) :
    finalVolumeMetric net tLast V = ∑ i ∈ net.nonPlantTanks, V tLast i := rfl

@[simp, grind =] theorem finalVolumeMetric_zero (net : SewerNetwork S) (tLast : ℤ) :
    finalVolumeMetric net tLast 0 = 0 := by simp [finalVolumeMetric]

/-- Nonnegativity of `finalVolumeMetric` when final volumes on `net.nonPlantTanks` are
nonnegative. -/
theorem finalVolumeMetric_nonneg {net : SewerNetwork S} {tLast : ℤ} {V : ℤ → S → ℝ}
    (hV : ∀ i ∈ net.nonPlantTanks, 0 ≤ V tLast i) : 0 ≤ finalVolumeMetric net tLast V :=
  Finset.sum_nonneg hV

/-- Total system volume metric `\sum_{n \in \mathcal{N}} \sum_{i \in \mathcal{S}} V_i(n)`. -/
def totalVolumeMetric (net : SewerNetwork S) (N : Finset ℤ) (V : ℤ → S → ℝ) : ℝ :=
  ∑ n ∈ N, ∑ i ∈ net.nonPlantTanks ∪ net.plants, V n i

/-- Unfolding equation for `totalVolumeMetric`. -/
theorem totalVolumeMetric_def (net : SewerNetwork S) (N : Finset ℤ) (V : ℤ → S → ℝ) :
    totalVolumeMetric net N V = ∑ n ∈ N, ∑ i, V n i := by
  rw [totalVolumeMetric, net.nonPlantTanks_union_plants]

@[simp, grind =] theorem totalVolumeMetric_zero (net : SewerNetwork S) (N : Finset ℤ) :
    totalVolumeMetric net N 0 = 0 := by simp [totalVolumeMetric]

/-- Nonnegativity of `totalVolumeMetric` when volumes are nonnegative across `N × Finset.univ`. -/
theorem totalVolumeMetric_nonneg {net : SewerNetwork S} {N : Finset ℤ} {V : ℤ → S → ℝ}
    (hV : ∀ n ∈ N, ∀ i, 0 ≤ V n i) : 0 ≤ totalVolumeMetric net N V := by
  rw [totalVolumeMetric_def]
  exact Finset.sum_nonneg fun n hn ↦ Finset.sum_nonneg fun i _ ↦ hV n hn i

/-- Balanced plant utilization metric `\sum_{n \in \mathcal{N}} \sum_{i \in \mathcal{T}}
(Q_i^{\mathrm{out}}(n) / Q_i^{\max} - (\sum_{j \in \mathcal{T}} Q_j^{\mathrm{out}}(n)) /
(\sum_{j \in \mathcal{T}} Q_j^{\max}))^2`. -/
noncomputable def balancedUtilizationMetric (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) : ℝ :=
  ∑ n ∈ N, ∑ i ∈ net.plants,
    (qOut n i / net.plantFlowMax i -
      (∑ j ∈ net.plants, qOut n j) / (∑ j ∈ net.plants, net.plantFlowMax j)) ^ 2

/-- Unfolding equation for `balancedUtilizationMetric`. -/
theorem balancedUtilizationMetric_def (net : SewerNetwork S) (N : Finset ℤ) (qOut : ℤ → S → ℝ) :
    balancedUtilizationMetric net N qOut =
      ∑ n ∈ N, ∑ i ∈ net.plants,
        (qOut n i / net.plantFlowMax i -
          (∑ j ∈ net.plants, qOut n j) / (∑ j ∈ net.plants, net.plantFlowMax j)) ^ 2 := rfl

@[simp, grind =] theorem balancedUtilizationMetric_zero (net : SewerNetwork S) (N : Finset ℤ) :
    balancedUtilizationMetric net N 0 = 0 := by simp [balancedUtilizationMetric]

/-- Nonnegativity of `balancedUtilizationMetric`. -/
theorem balancedUtilizationMetric_nonneg (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) : 0 ≤ balancedUtilizationMetric net N qOut :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Balanced outflow metric `\sum_{n \in \mathcal{N}} \sum_{i \in \mathcal{T}}
((|\mathcal{N}| Q_i^{\mathrm{out}}(n) - \sum_{l \in \mathcal{N}} Q_i^{\mathrm{out}}(l)) /
Q_i^{\max})^2`. -/
noncomputable def balancedOutflowMetric (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) : ℝ :=
  ∑ n ∈ N, ∑ i ∈ net.plants,
    (((N.card : ℝ) * qOut n i - ∑ l ∈ N, qOut l i) / net.plantFlowMax i) ^ 2

/-- Unfolding equation for `balancedOutflowMetric`. -/
theorem balancedOutflowMetric_def (net : SewerNetwork S) (N : Finset ℤ) (qOut : ℤ → S → ℝ) :
    balancedOutflowMetric net N qOut =
      ∑ n ∈ N, ∑ i ∈ net.plants,
        (((N.card : ℝ) * qOut n i - ∑ l ∈ N, qOut l i) / net.plantFlowMax i) ^ 2 := rfl

@[simp, grind =] theorem balancedOutflowMetric_zero (net : SewerNetwork S) (N : Finset ℤ) :
    balancedOutflowMetric net N 0 = 0 := by simp [balancedOutflowMetric]

/-- Nonnegativity of `balancedOutflowMetric`. -/
theorem balancedOutflowMetric_nonneg (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) : 0 ≤ balancedOutflowMetric net N qOut :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Metrics

/-! ### 2. Linear Approximation Exactness and Bilinear Nonconvexity -/

section ExactnessAndNonconvexity

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- When estimated plant concentrations `\hat{\xi}_i(n)` agree with `\xi_i(n)` on
`N × net.plants`, `linearPollutantReleaseMetric` equals `exactPollutantReleaseMetric`. -/
theorem linearPollutantReleaseMetric_eq_exactPollutantReleaseMetric {m : ℕ}
    (net : SewerNetwork S) (N : Finset ℤ) (wPR : Fin m → ℝ) (qOut : ℤ → S → ℝ)
    (ξ ξHat : ℤ → S → Fin m → ℝ)
    (hξ : ∀ n ∈ N, ∀ i ∈ net.plants, ∀ c, ξHat n i c = ξ n i c) :
    linearPollutantReleaseMetric net N wPR qOut ξHat =
      exactPollutantReleaseMetric net N wPR qOut ξ := by
  rw [linearPollutantReleaseMetric_def, exactPollutantReleaseMetric_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun i hi ↦ by rw [hξ n hn i hi c]

private lemma exactPollutantReleaseMetric_basis {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) {n₀ : ℤ} (hn₀ : n₀ ∈ N) {i₀ : S} (hi₀ : i₀ ∈ net.plants) (c₀ : Fin m)
    (a b : ℝ) :
    exactPollutantReleaseMetric net N wPR
        (fun n i ↦ if n = n₀ ∧ i = i₀ then a else 0)
        (fun n i c ↦ if n = n₀ ∧ i = i₀ ∧ c = c₀ then b else 0) =
      wPR c₀ * (a * b) := by
  classical
  rw [exactPollutantReleaseMetric_def]
  have hterm : ∀ c : Fin m,
      wPR c * ∑ n ∈ N, ∑ i ∈ net.plants,
          (if n = n₀ ∧ i = i₀ then a else 0) *
            (if n = n₀ ∧ i = i₀ ∧ c = c₀ then b else 0) =
        if c = c₀ then wPR c₀ * (a * b) else 0 := by
    intro c
    by_cases hc : c = c₀
    · subst hc
      have hsumN : ∑ n ∈ N, ∑ i ∈ net.plants,
          (if n = n₀ ∧ i = i₀ then a else 0) *
            (if n = n₀ ∧ i = i₀ ∧ c = c then b else 0) = a * b := by
        rw [Finset.sum_eq_single n₀]
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [hi]
          · intro hi; exact False.elim (hi hi₀)
        · intro n _ hn; exact Finset.sum_eq_zero fun i _ ↦ by simp [hn]
        · intro hn; exact False.elim (hn hn₀)
      rw [hsumN]; simp
    · have hzero : ∑ n ∈ N, ∑ i ∈ net.plants,
          (if n = n₀ ∧ i = i₀ then a else 0) *
            (if n = n₀ ∧ i = i₀ ∧ c = c₀ then b else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hc]
      rw [hzero, mul_zero]; simp [hc]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  simp

/-- Failure of joint convexity of `exactPollutantReleaseMetric`: whenever `N` and `net.plants` are
nonempty and `∃ c, 0 < wPR c`, `(qOut, ξ) ↦ exactPollutantReleaseMetric net N wPR qOut ξ` fails
`ConvexOn` on the nonnegative orthant. -/
theorem not_convexOn_exactPollutantReleaseMetric {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) (hN : N.Nonempty) (hPlants : net.plants.Nonempty) (hw : ∃ c, 0 < wPR c) :
    ¬ ConvexOn ℝ
        {p : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) |
          (∀ n i, 0 ≤ p.1 n i) ∧ (∀ n i c, 0 ≤ p.2 n i c)}
        (fun p ↦ exactPollutantReleaseMetric net N wPR p.1 p.2) := by
  classical
  intro hconv
  obtain ⟨n₀, hn₀⟩ := hN; obtain ⟨i₀, hi₀⟩ := hPlants; obtain ⟨c₀, hc₀⟩ := hw
  let q₁ : ℤ → S → ℝ := fun n i ↦ if n = n₀ ∧ i = i₀ then 1 else 0
  let ξ₂ : ℤ → S → Fin m → ℝ := fun n i c ↦ if n = n₀ ∧ i = i₀ ∧ c = c₀ then 1 else 0
  let p₁ : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) := (q₁, 0)
  let p₂ : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) := (0, ξ₂)
  have hp₁ : p₁ ∈ {p : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) |
      (∀ n i, 0 ≤ p.1 n i) ∧ (∀ n i c, 0 ≤ p.2 n i c)} :=
    ⟨fun n i ↦ by dsimp [p₁, q₁]; split_ifs <;> norm_num, fun _ _ _ ↦ le_rfl⟩
  have hp₂ : p₂ ∈ {p : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) |
      (∀ n i, 0 ≤ p.1 n i) ∧ (∀ n i c, 0 ≤ p.2 n i c)} :=
    ⟨fun _ _ ↦ le_rfl, fun n i c ↦ by dsimp [p₂, ξ₂]; split_ifs <;> norm_num⟩
  have hmid := hconv.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by ring)
  have h1 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1 =
      fun n i ↦ if n = n₀ ∧ i = i₀ then (1 / 2 : ℝ) else 0 := by
    ext n i; simp [p₁, p₂, q₁]
  have h2 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 =
      fun n i c ↦ if n = n₀ ∧ i = i₀ ∧ c = c₀ then (1 / 2 : ℝ) else 0 := by
    ext n i c; simp [p₁, p₂, ξ₂]
  change exactPollutantReleaseMetric net N wPR
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1 ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 ≤
    (1 / 2 : ℝ) • exactPollutantReleaseMetric net N wPR p₁.1 p₁.2 +
      (1 / 2 : ℝ) • exactPollutantReleaseMetric net N wPR p₂.1 p₂.2 at hmid
  rw [exactPollutantReleaseMetric_zero_conc, exactPollutantReleaseMetric_zero_qOut, h1, h2,
    exactPollutantReleaseMetric_basis net N wPR hn₀ hi₀ c₀] at hmid
  simp only [smul_eq_mul, mul_zero, add_zero] at hmid
  linarith

/-- Failure of joint concavity of `exactPollutantReleaseMetric`: whenever `N` and `net.plants` are
nonempty and `∃ c, 0 < wPR c`, `(qOut, ξ) ↦ exactPollutantReleaseMetric net N wPR qOut ξ` fails
`ConcaveOn` on the nonnegative orthant. -/
theorem not_concaveOn_exactPollutantReleaseMetric {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) (hN : N.Nonempty) (hPlants : net.plants.Nonempty) (hw : ∃ c, 0 < wPR c) :
    ¬ ConcaveOn ℝ
        {p : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) |
          (∀ n i, 0 ≤ p.1 n i) ∧ (∀ n i c, 0 ≤ p.2 n i c)}
        (fun p ↦ exactPollutantReleaseMetric net N wPR p.1 p.2) := by
  classical
  intro hconc
  obtain ⟨n₀, hn₀⟩ := hN; obtain ⟨i₀, hi₀⟩ := hPlants; obtain ⟨c₀, hc₀⟩ := hw
  let q₂ : ℤ → S → ℝ := fun n i ↦ if n = n₀ ∧ i = i₀ then 1 else 0
  let ξ₂ : ℤ → S → Fin m → ℝ := fun n i c ↦ if n = n₀ ∧ i = i₀ ∧ c = c₀ then 1 else 0
  let p₁ : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) := (0, 0)
  let p₂ : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) := (q₂, ξ₂)
  have hp₁ : p₁ ∈ {p : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) |
      (∀ n i, 0 ≤ p.1 n i) ∧ (∀ n i c, 0 ≤ p.2 n i c)} :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩
  have hp₂ : p₂ ∈ {p : (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) |
      (∀ n i, 0 ≤ p.1 n i) ∧ (∀ n i c, 0 ≤ p.2 n i c)} :=
    ⟨fun n i ↦ by dsimp [p₂, q₂]; split_ifs <;> norm_num,
      fun n i c ↦ by dsimp [p₂, ξ₂]; split_ifs <;> norm_num⟩
  have hmid := hconc.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by ring)
  have hf₂ : exactPollutantReleaseMetric net N wPR p₂.1 p₂.2 = wPR c₀ := by
    simpa [p₂, q₂, ξ₂] using exactPollutantReleaseMetric_basis net N wPR hn₀ hi₀ c₀ 1 1
  have h1 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1 =
      fun n i ↦ if n = n₀ ∧ i = i₀ then (1 / 2 : ℝ) else 0 := by
    ext n i; simp [p₁, p₂, q₂]
  have h2 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 =
      fun n i c ↦ if n = n₀ ∧ i = i₀ ∧ c = c₀ then (1 / 2 : ℝ) else 0 := by
    ext n i c; simp [p₁, p₂, ξ₂]
  change (1 / 2 : ℝ) • exactPollutantReleaseMetric net N wPR p₁.1 p₁.2 +
      (1 / 2 : ℝ) • exactPollutantReleaseMetric net N wPR p₂.1 p₂.2 ≤
    exactPollutantReleaseMetric net N wPR
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1 ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 at hmid
  rw [exactPollutantReleaseMetric_zero_qOut, hf₂, h1, h2,
    exactPollutantReleaseMetric_basis net N wPR hn₀ hi₀ c₀] at hmid
  simp only [smul_eq_mul, mul_zero, zero_add] at hmid
  linarith

end ExactnessAndNonconvexity

/-! ### 3. Convexity, Continuity, and Linear Epigraph Equivalence of Individual Metrics -/

section MetricConvexity

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Convexity of `floodingMetric` over `Set.univ`. -/
theorem convexOn_floodingMetric (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) :
    ConvexOn ℝ Set.univ (floodingMetric net N δ) := by
  refine convexOn_linear_fn (floodingMetric net N δ) (fun x y ↦ ?_) (fun c x ↦ ?_)
  · simp only [floodingMetric_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  · simp only [floodingMetric_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Continuity of `floodingMetric` in flood flows. -/
@[fun_prop] theorem continuous_floodingMetric (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) :
    Continuous (floodingMetric net N δ) := by
  rw [show floodingMetric net N δ = fun qF ↦ δ * ∑ n ∈ N, ∑ i ∈ net.virtualTanks, qF n i from
    funext fun qF ↦ floodingMetric_def net N δ qF]
  exact continuous_const.mul (continuous_finset_sum _ fun n _ ↦
    continuous_finset_sum _ fun i _ ↦ continuous_eval₂ n i)

/-- Convexity of `csoMetric` over `Set.univ`. -/
theorem convexOn_csoMetric (net : SewerNetwork S) (N : Finset ℤ) :
    ConvexOn ℝ Set.univ (csoMetric net N) := by
  refine convexOn_linear_fn (csoMetric net N) (fun x y ↦ ?_) (fun c x ↦ ?_)
  · simp only [csoMetric_def, Pi.add_apply, Finset.sum_add_distrib]
  · simp only [csoMetric_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Continuity of `csoMetric` in CSO flows. -/
@[fun_prop] theorem continuous_csoMetric (net : SewerNetwork S) (N : Finset ℤ) :
    Continuous (csoMetric net N) := by
  rw [show csoMetric net N = fun qCSO ↦ ∑ n ∈ N, ∑ i ∈ net.plants, qCSO n i from
    funext fun qCSO ↦ csoMetric_def net N qCSO]
  exact continuous_finset_sum _ fun n _ ↦ continuous_finset_sum _ fun i _ ↦ continuous_eval₂ n i

/-- Convexity of `linearPollutantReleaseMetric` in plant effluent flows over `Set.univ`. -/
theorem convexOn_linearPollutantReleaseMetric {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wPR : Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ) :
    ConvexOn ℝ Set.univ (fun qOut ↦ linearPollutantReleaseMetric net N wPR qOut ξHat) := by
  refine convexOn_linear_fn (fun qOut ↦ linearPollutantReleaseMetric net N wPR qOut ξHat)
    (fun x y ↦ ?_) (fun c x ↦ ?_)
  · simp only [linearPollutantReleaseMetric_def, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      mul_add]
  · simp only [linearPollutantReleaseMetric_def, Pi.smul_apply, smul_eq_mul]
    have hpull : ∀ k : Fin m, wPR k * ∑ n ∈ N, ∑ i ∈ net.plants, c * x n i * ξHat n i k =
        c * (wPR k * ∑ n ∈ N, ∑ i ∈ net.plants, x n i * ξHat n i k) := fun k ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    simp_rw [hpull, ← Finset.mul_sum]

/-- Continuity of `linearPollutantReleaseMetric` in plant effluent flows. -/
@[fun_prop] theorem continuous_linearPollutantReleaseMetric {m : ℕ} (net : SewerNetwork S)
    (N : Finset ℤ) (wPR : Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ) :
    Continuous (fun qOut ↦ linearPollutantReleaseMetric net N wPR qOut ξHat) := by
  rw [show (fun qOut ↦ linearPollutantReleaseMetric net N wPR qOut ξHat) =
      fun qOut ↦ ∑ c : Fin m, wPR c * ∑ n ∈ N, ∑ i ∈ net.plants, qOut n i * ξHat n i c from
    funext fun qOut ↦ linearPollutantReleaseMetric_def net N wPR qOut ξHat]
  exact continuous_finset_sum _ fun c _ ↦ continuous_const.mul (continuous_finset_sum _ fun n _ ↦
    continuous_finset_sum _ fun i _ ↦ (continuous_eval₂ n i).mul continuous_const)

private lemma microbialGrowthMetric_add {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wMG : Fin r → ℝ) (x y : ℤ → S → Fin r → ℝ) :
    microbialGrowthMetric net N wMG (x + y) =
      microbialGrowthMetric net N wMG x + microbialGrowthMetric net N wMG y := by
  simp only [microbialGrowthMetric_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma microbialGrowthMetric_smul {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wMG : Fin r → ℝ) (c : ℝ) (x : ℤ → S → Fin r → ℝ) :
    microbialGrowthMetric net N wMG (c • x) = c * microbialGrowthMetric net N wMG x := by
  simp only [microbialGrowthMetric_def, Pi.smul_apply, smul_eq_mul]
  have hpull : ∀ k : Fin r, wMG k * ∑ n ∈ N, ∑ i ∈ net.plants, net.plantVol i * (c * x n i k) =
      c * (wMG k * ∑ n ∈ N, ∑ i ∈ net.plants, net.plantVol i * x n i k) := fun k ↦ by
    simp_rw [mul_left_comm (net.plantVol _) c, ← Finset.mul_sum]; ring
  simp_rw [hpull, ← Finset.mul_sum]

/-- Convexity of `microbialGrowthMetric` over `Set.univ`. -/
theorem convexOn_microbialGrowthMetric {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wMG : Fin r → ℝ) : ConvexOn ℝ Set.univ (microbialGrowthMetric net N wMG) :=
  convexOn_linear_fn (microbialGrowthMetric net N wMG)
    (microbialGrowthMetric_add net N wMG) (microbialGrowthMetric_smul net N wMG)

/-- Concavity of `microbialGrowthMetric` over `Set.univ`. -/
theorem concaveOn_microbialGrowthMetric {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (wMG : Fin r → ℝ) : ConcaveOn ℝ Set.univ (microbialGrowthMetric net N wMG) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  rw [microbialGrowthMetric_add, microbialGrowthMetric_smul, microbialGrowthMetric_smul,
    smul_eq_mul, smul_eq_mul]

/-- Continuity of `microbialGrowthMetric` in reaction rates. -/
@[fun_prop] theorem continuous_microbialGrowthMetric {r : ℕ} (net : SewerNetwork S)
    (N : Finset ℤ) (wMG : Fin r → ℝ) : Continuous (microbialGrowthMetric net N wMG) := by
  rw [show microbialGrowthMetric net N wMG =
      fun T ↦ ∑ k : Fin r, wMG k * ∑ n ∈ N, ∑ i ∈ net.plants, net.plantVol i * T n i k from
    funext fun T ↦ microbialGrowthMetric_def net N wMG T]
  exact continuous_finset_sum _ fun k _ ↦ continuous_const.mul (continuous_finset_sum _ fun n _ ↦
    continuous_finset_sum _ fun i _ ↦ continuous_const.mul (continuous_eval₃ n i k))

/-- Convexity of `finalVolumeMetric` over `Set.univ`. -/
theorem convexOn_finalVolumeMetric (net : SewerNetwork S) (tLast : ℤ) :
    ConvexOn ℝ Set.univ (finalVolumeMetric net tLast) := by
  refine convexOn_linear_fn (finalVolumeMetric net tLast) (fun x y ↦ ?_) (fun c x ↦ ?_)
  · simp only [finalVolumeMetric_def, Pi.add_apply, Finset.sum_add_distrib]
  · simp only [finalVolumeMetric_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Continuity of `finalVolumeMetric` in storage volumes. -/
@[fun_prop] theorem continuous_finalVolumeMetric (net : SewerNetwork S) (tLast : ℤ) :
    Continuous (finalVolumeMetric net tLast) := by
  rw [show finalVolumeMetric net tLast = fun V ↦ ∑ i ∈ net.nonPlantTanks, V tLast i from
    funext fun V ↦ finalVolumeMetric_def net tLast V]
  exact continuous_finset_sum _ fun i _ ↦ continuous_eval₂ tLast i

/-- Convexity of `totalVolumeMetric` over `Set.univ`. -/
theorem convexOn_totalVolumeMetric (net : SewerNetwork S) (N : Finset ℤ) :
    ConvexOn ℝ Set.univ (totalVolumeMetric net N) := by
  refine convexOn_linear_fn (totalVolumeMetric net N) (fun x y ↦ ?_) (fun c x ↦ ?_)
  · simp only [totalVolumeMetric_def, Pi.add_apply, Finset.sum_add_distrib]
  · simp only [totalVolumeMetric_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Continuity of `totalVolumeMetric` in storage volumes. -/
@[fun_prop] theorem continuous_totalVolumeMetric (net : SewerNetwork S) (N : Finset ℤ) :
    Continuous (totalVolumeMetric net N) := by
  rw [show totalVolumeMetric net N = fun V ↦ ∑ n ∈ N, ∑ i, V n i from
    funext fun V ↦ totalVolumeMetric_def net N V]
  exact continuous_finset_sum _ fun n _ ↦ continuous_finset_sum _ fun i _ ↦ continuous_eval₂ n i

/-- Convexity of `regulationViolationMetric` over `Set.univ` under nonnegative weights `wRV`. -/
theorem convexOn_regulationViolationMetric {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    {wRV : Fin m → ℝ} (hw : ∀ c, 0 ≤ wRV c) (ξMax : S → Fin m → ℝ) :
    ConvexOn ℝ Set.univ (regulationViolationMetric net N wRV ξMax) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [regulationViolationMetric_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hcomb : a * (wRV c * ∑ n ∈ N, ∑ i ∈ net.plants, max (x n i c - ξMax i c) 0) +
        b * (wRV c * ∑ n ∈ N, ∑ i ∈ net.plants, max (y n i c - ξMax i c) 0) =
      wRV c * ∑ n ∈ N, ∑ i ∈ net.plants,
        (a * max (x n i c - ξMax i c) 0 + b * max (y n i c - ξMax i c) 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
    Finset.sum_le_sum fun i _ ↦ ?_) (hw c)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, max_le_iff]
  refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
  have hlin : a * x n i c + b * y n i c - ξMax i c =
      a * (x n i c - ξMax i c) + b * (y n i c - ξMax i c) := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]; ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

/-- Continuity of `regulationViolationMetric` in plant concentrations. -/
@[fun_prop] theorem continuous_regulationViolationMetric {m : ℕ} (net : SewerNetwork S)
    (N : Finset ℤ) (wRV : Fin m → ℝ) (ξMax : S → Fin m → ℝ) :
    Continuous (regulationViolationMetric net N wRV ξMax) := by
  rw [show regulationViolationMetric net N wRV ξMax =
      fun ξ ↦ ∑ c : Fin m, wRV c * ∑ n ∈ N, ∑ i ∈ net.plants, max (ξ n i c - ξMax i c) 0 from
    funext fun ξ ↦ regulationViolationMetric_def net N wRV ξMax ξ]
  exact continuous_finset_sum _ fun c _ ↦ continuous_const.mul (continuous_finset_sum _ fun n _ ↦
    continuous_finset_sum _ fun i _ ↦
      ((continuous_eval₃ n i c).sub continuous_const).max continuous_const)

/-- **Linear epigraph equivalence for `regulationViolationMetric`**: under nonnegative `wRV`,
`regulationViolationMetric net N wRV ξMax ξ ≤ zTot` holds if and only if there exist nonnegative
slack variables `z n i c ≥ ξ n i c - ξMax i c` whose weighted sum is at most `zTot`. -/
theorem regulationViolationMetric_le_iff_exists {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    {wRV : Fin m → ℝ} (hw : ∀ c, 0 ≤ wRV c) (ξMax : S → Fin m → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (zTot : ℝ) :
    regulationViolationMetric net N wRV ξMax ξ ≤ zTot ↔
      ∃ z : ℤ → S → Fin m → ℝ,
        (∀ n ∈ N, ∀ i ∈ net.plants, ∀ c, 0 ≤ z n i c ∧ ξ n i c - ξMax i c ≤ z n i c) ∧
        (∑ c : Fin m, wRV c * ∑ n ∈ N, ∑ i ∈ net.plants, z n i c ≤ zTot) := by
  constructor
  · intro hle
    refine ⟨fun n i c ↦ max (ξ n i c - ξMax i c) 0, fun _ _ _ _ _ ↦
      ⟨le_max_right _ _, le_max_left _ _⟩, ?_⟩
    rwa [← regulationViolationMetric_def]
  · rintro ⟨z, hz, hsum⟩
    rw [regulationViolationMetric_def]
    exact le_trans (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun i hi ↦
        max_le (hz n hn i hi c).2 (hz n hn i hi c).1) (hw c)) hsum

/-- Convexity of `actuationSlopeMetric` over `Set.univ`. -/
theorem convexOn_actuationSlopeMetric (net : SewerNetwork S) (N : Finset ℤ) :
    ConvexOn ℝ Set.univ (actuationSlopeMetric net N) := by
  rw [show actuationSlopeMetric net N =
      fun qPipe ↦ ∑ j ∈ N ×ˢ net.actuators, (qPipe j.1 j.2 - qPipe (j.1 - 1) j.2) ^ 2 from by
    ext qPipe; rw [actuationSlopeMetric_def, Finset.sum_product]]
  exact convexOn_sum_sq_fn (N ×ˢ net.actuators)
    (fun j (qPipe : ℤ → S × S → ℝ) ↦ qPipe j.1 j.2 - qPipe (j.1 - 1) j.2)
    (fun j x y ↦ by simp only [Pi.add_apply]; ring)
    (fun j c x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Continuity of `actuationSlopeMetric` in pipe flows. -/
@[fun_prop] theorem continuous_actuationSlopeMetric (net : SewerNetwork S) (N : Finset ℤ) :
    Continuous (actuationSlopeMetric net N) := by
  rw [show actuationSlopeMetric net N =
      fun qPipe ↦ ∑ n ∈ N, ∑ e ∈ net.actuators, (qPipe n e - qPipe (n - 1) e) ^ 2 from
    funext fun qPipe ↦ actuationSlopeMetric_def net N qPipe]
  exact continuous_finset_sum _ fun n _ ↦ continuous_finset_sum _ fun e _ ↦
    ((continuous_eval₂ n e).sub (continuous_eval₂ (n - 1) e)).pow 2

/-- Convexity of `actuationCurvatureMetric` over `Set.univ`. -/
theorem convexOn_actuationCurvatureMetric (net : SewerNetwork S) (N : Finset ℤ) :
    ConvexOn ℝ Set.univ (actuationCurvatureMetric net N) := by
  rw [show actuationCurvatureMetric net N = fun qPipe ↦ ∑ j ∈ N ×ˢ net.actuators,
      (qPipe j.1 j.2 - 2 * qPipe (j.1 - 1) j.2 + qPipe (j.1 - 2) j.2) ^ 2 from by
    ext qPipe; rw [actuationCurvatureMetric_def, Finset.sum_product]]
  exact convexOn_sum_sq_fn (N ×ˢ net.actuators)
    (fun j (qPipe : ℤ → S × S → ℝ) ↦
      qPipe j.1 j.2 - 2 * qPipe (j.1 - 1) j.2 + qPipe (j.1 - 2) j.2)
    (fun j x y ↦ by simp only [Pi.add_apply]; ring)
    (fun j c x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Continuity of `actuationCurvatureMetric` in pipe flows. -/
@[fun_prop] theorem continuous_actuationCurvatureMetric (net : SewerNetwork S) (N : Finset ℤ) :
    Continuous (actuationCurvatureMetric net N) := by
  rw [show actuationCurvatureMetric net N = fun qPipe ↦ ∑ n ∈ N, ∑ e ∈ net.actuators,
      (qPipe n e - 2 * qPipe (n - 1) e + qPipe (n - 2) e) ^ 2 from
    funext fun qPipe ↦ actuationCurvatureMetric_def net N qPipe]
  exact continuous_finset_sum _ fun n _ ↦ continuous_finset_sum _ fun e _ ↦
    (((continuous_eval₂ n e).sub (continuous_const.mul (continuous_eval₂ (n - 1) e))).add
      (continuous_eval₂ (n - 2) e)).pow 2

/-- Convexity of `balancedUtilizationMetric` over `Set.univ`. -/
theorem convexOn_balancedUtilizationMetric (net : SewerNetwork S) (N : Finset ℤ) :
    ConvexOn ℝ Set.univ (balancedUtilizationMetric net N) := by
  rw [show balancedUtilizationMetric net N = fun qOut ↦ ∑ p ∈ N ×ˢ net.plants,
      (qOut p.1 p.2 / net.plantFlowMax p.2 -
        (∑ j ∈ net.plants, qOut p.1 j) / (∑ j ∈ net.plants, net.plantFlowMax j)) ^ 2 from by
    ext qOut; rw [balancedUtilizationMetric_def, Finset.sum_product]]
  exact convexOn_sum_sq_fn (N ×ˢ net.plants)
    (fun p (qOut : ℤ → S → ℝ) ↦ qOut p.1 p.2 / net.plantFlowMax p.2 -
      (∑ j ∈ net.plants, qOut p.1 j) / (∑ j ∈ net.plants, net.plantFlowMax j))
    (fun p x y ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring)
    (fun p c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring)

/-- Continuity of `balancedUtilizationMetric` in plant effluent flows. -/
@[fun_prop] theorem continuous_balancedUtilizationMetric (net : SewerNetwork S) (N : Finset ℤ) :
    Continuous (balancedUtilizationMetric net N) := by
  rw [show balancedUtilizationMetric net N = fun qOut ↦ ∑ n ∈ N, ∑ i ∈ net.plants,
      (qOut n i / net.plantFlowMax i -
        (∑ j ∈ net.plants, qOut n j) / (∑ j ∈ net.plants, net.plantFlowMax j)) ^ 2 from
    funext fun qOut ↦ balancedUtilizationMetric_def net N qOut]
  exact continuous_finset_sum _ fun n _ ↦ continuous_finset_sum _ fun i _ ↦
    (((continuous_eval₂ n i).div_const _).sub
      ((continuous_finset_sum _ fun j _ ↦ continuous_eval₂ n j).div_const _)).pow 2

/-- Convexity of `balancedOutflowMetric` over `Set.univ`. -/
theorem convexOn_balancedOutflowMetric (net : SewerNetwork S) (N : Finset ℤ) :
    ConvexOn ℝ Set.univ (balancedOutflowMetric net N) := by
  rw [show balancedOutflowMetric net N = fun qOut ↦ ∑ p ∈ N ×ˢ net.plants,
      (((N.card : ℝ) * qOut p.1 p.2 - ∑ l ∈ N, qOut l p.2) / net.plantFlowMax p.2) ^ 2 from by
    ext qOut; rw [balancedOutflowMetric_def, Finset.sum_product]]
  exact convexOn_sum_sq_fn (N ×ˢ net.plants)
    (fun p (qOut : ℤ → S → ℝ) ↦
      ((N.card : ℝ) * qOut p.1 p.2 - ∑ l ∈ N, qOut l p.2) / net.plantFlowMax p.2)
    (fun p x y ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring)
    (fun p c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring)

/-- Continuity of `balancedOutflowMetric` in plant effluent flows. -/
@[fun_prop] theorem continuous_balancedOutflowMetric (net : SewerNetwork S) (N : Finset ℤ) :
    Continuous (balancedOutflowMetric net N) := by
  rw [show balancedOutflowMetric net N = fun qOut ↦ ∑ n ∈ N, ∑ i ∈ net.plants,
      (((N.card : ℝ) * qOut n i - ∑ l ∈ N, qOut l i) / net.plantFlowMax i) ^ 2 from
    funext fun qOut ↦ balancedOutflowMetric_def net N qOut]
  exact continuous_finset_sum _ fun n _ ↦ continuous_finset_sum _ fun i _ ↦
    (((continuous_const.mul (continuous_eval₂ n i)).sub
      (continuous_finset_sum _ fun l _ ↦ continuous_eval₂ l i)).div_const _).pow 2

end MetricConvexity

/-! ### 4. Rotated Second-Order Cone and Lorentz Cone Epigraph Reformulations -/

section SecondOrderConeEpigraph

/-- **General rotated second-order cone epigraph equivalence for finite sums of squares**: for any
finite type `ι`, `u : ι → ℝ`, and `t : ℝ`, `(∑ j : ι, (u j) ^ 2) ≤ t` holds iff
`((1/2, t), WithLp.toLp 2 u) ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ ι)`. -/
theorem sq_sum_le_iff_mem_rotatedSecondOrderCone {ι : Type*} [Fintype ι] (u : ι → ℝ) (t : ℝ) :
    (∑ j : ι, (u j) ^ 2) ≤ t ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t), WithLp.toLp 2 u) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ ι) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ j : ι, (u j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm, show 2 * (1 / 2 : ℝ) * t = t by ring]
  exact ⟨fun hle ↦ ⟨by norm_num, (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j)).trans hle, hle⟩,
    fun ⟨_, _, hle⟩ ↦ hle⟩

/-- **Lorentz second-order cone epigraph equivalence for finite sums of squares** transferred
from `sq_sum_le_iff_mem_rotatedSecondOrderCone` via `ProperCone.rotatedSecondOrderEquiv`. -/
theorem sq_sum_le_iff_mem_secondOrderCone {ι : Type*} [Fintype ι] (u : ι → ℝ) (t : ℝ) :
    (∑ j : ι, (u j) ^ 2) ≤ t ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ ι)
          (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t), WithLp.toLp 2 u)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff]
  exact sq_sum_le_iff_mem_rotatedSecondOrderCone u t

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Residual vector on `↥N × ↥net.actuators` for `actuationSlopeMetric`. -/
def actuationSlopeVec (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) (j : ↥N × ↥net.actuators) : ℝ :=
  qPipe j.1.1 j.2.1 - qPipe (j.1.1 - 1) j.2.1

/-- Definitional equality for `actuationSlopeVec`. -/
theorem actuationSlopeVec_def (net : SewerNetwork S) (N : Finset ℤ) (qPipe : ℤ → S × S → ℝ) :
    actuationSlopeVec net N qPipe = fun j ↦ qPipe j.1.1 j.2.1 - qPipe (j.1.1 - 1) j.2.1 := rfl

@[simp, grind =] theorem actuationSlopeVec_apply (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) (j : ↥N × ↥net.actuators) :
    actuationSlopeVec net N qPipe j = qPipe j.1.1 j.2.1 - qPipe (j.1.1 - 1) j.2.1 := rfl

/-- `actuationSlopeMetric` equals the sum of squares of `actuationSlopeVec`. -/
theorem actuationSlopeMetric_eq_sum_sq (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) :
    actuationSlopeMetric net N qPipe =
      ∑ j : ↥N × ↥net.actuators, (actuationSlopeVec net N qPipe j) ^ 2 := by
  rw [actuationSlopeMetric_def, Fintype.sum_prod_type, ← Finset.sum_coe_sort N]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_coe_sort net.actuators]; rfl

/-- **Rotated second-order cone epigraph reformulation of `actuationSlopeMetric`**. -/
theorem actuationSlopeMetric_le_iff_mem_rotatedSecondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qPipe : ℤ → S × S → ℝ) (t : ℝ) :
    actuationSlopeMetric net N qPipe ≤ t ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
          WithLp.toLp 2 (actuationSlopeVec net N qPipe)) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (↥N × ↥net.actuators)) := by
  rw [actuationSlopeMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_rotatedSecondOrderCone (actuationSlopeVec net N qPipe) t

/-- **Lorentz second-order cone epigraph reformulation of `actuationSlopeMetric`**. -/
theorem actuationSlopeMetric_le_iff_mem_secondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qPipe : ℤ → S × S → ℝ) (t : ℝ) :
    actuationSlopeMetric net N qPipe ≤ t ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (↥N × ↥net.actuators))
          (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
            WithLp.toLp 2 (actuationSlopeVec net N qPipe))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (↥N × ↥net.actuators))) := by
  rw [actuationSlopeMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_secondOrderCone (actuationSlopeVec net N qPipe) t

/-- Residual vector on `↥N × ↥net.actuators` for `actuationCurvatureMetric`. -/
def actuationCurvatureVec (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) (j : ↥N × ↥net.actuators) : ℝ :=
  qPipe j.1.1 j.2.1 - 2 * qPipe (j.1.1 - 1) j.2.1 + qPipe (j.1.1 - 2) j.2.1

/-- Definitional equality for `actuationCurvatureVec`. -/
theorem actuationCurvatureVec_def (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) :
    actuationCurvatureVec net N qPipe =
      fun j ↦ qPipe j.1.1 j.2.1 - 2 * qPipe (j.1.1 - 1) j.2.1 + qPipe (j.1.1 - 2) j.2.1 := rfl

@[simp, grind =] theorem actuationCurvatureVec_apply (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) (j : ↥N × ↥net.actuators) :
    actuationCurvatureVec net N qPipe j =
      qPipe j.1.1 j.2.1 - 2 * qPipe (j.1.1 - 1) j.2.1 + qPipe (j.1.1 - 2) j.2.1 := rfl

/-- `actuationCurvatureMetric` equals the sum of squares of `actuationCurvatureVec`. -/
theorem actuationCurvatureMetric_eq_sum_sq (net : SewerNetwork S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) :
    actuationCurvatureMetric net N qPipe =
      ∑ j : ↥N × ↥net.actuators, (actuationCurvatureVec net N qPipe j) ^ 2 := by
  rw [actuationCurvatureMetric_def, Fintype.sum_prod_type, ← Finset.sum_coe_sort N]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_coe_sort net.actuators]; rfl

/-- **Rotated second-order cone epigraph reformulation of `actuationCurvatureMetric`**. -/
theorem actuationCurvatureMetric_le_iff_mem_rotatedSecondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qPipe : ℤ → S × S → ℝ) (t : ℝ) :
    actuationCurvatureMetric net N qPipe ≤ t ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
          WithLp.toLp 2 (actuationCurvatureVec net N qPipe)) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (↥N × ↥net.actuators)) := by
  rw [actuationCurvatureMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_rotatedSecondOrderCone (actuationCurvatureVec net N qPipe) t

/-- **Lorentz second-order cone epigraph reformulation of `actuationCurvatureMetric`**. -/
theorem actuationCurvatureMetric_le_iff_mem_secondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qPipe : ℤ → S × S → ℝ) (t : ℝ) :
    actuationCurvatureMetric net N qPipe ≤ t ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (↥N × ↥net.actuators))
          (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
            WithLp.toLp 2 (actuationCurvatureVec net N qPipe))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (↥N × ↥net.actuators))) := by
  rw [actuationCurvatureMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_secondOrderCone (actuationCurvatureVec net N qPipe) t

/-- Residual vector on `↥N × ↥net.plants` for `balancedUtilizationMetric`. -/
noncomputable def balancedUtilizationVec (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) (p : ↥N × ↥net.plants) : ℝ :=
  qOut p.1.1 p.2.1 / net.plantFlowMax p.2.1 -
    (∑ j ∈ net.plants, qOut p.1.1 j) / (∑ j ∈ net.plants, net.plantFlowMax j)

/-- Definitional equality for `balancedUtilizationVec`. -/
theorem balancedUtilizationVec_def (net : SewerNetwork S) (N : Finset ℤ) (qOut : ℤ → S → ℝ) :
    balancedUtilizationVec net N qOut = fun p ↦
      qOut p.1.1 p.2.1 / net.plantFlowMax p.2.1 -
        (∑ j ∈ net.plants, qOut p.1.1 j) / (∑ j ∈ net.plants, net.plantFlowMax j) := rfl

@[simp, grind =] theorem balancedUtilizationVec_apply (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) (p : ↥N × ↥net.plants) :
    balancedUtilizationVec net N qOut p =
      qOut p.1.1 p.2.1 / net.plantFlowMax p.2.1 -
        (∑ j ∈ net.plants, qOut p.1.1 j) / (∑ j ∈ net.plants, net.plantFlowMax j) := rfl

/-- `balancedUtilizationMetric` equals the sum of squares of `balancedUtilizationVec`. -/
theorem balancedUtilizationMetric_eq_sum_sq (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) :
    balancedUtilizationMetric net N qOut =
      ∑ p : ↥N × ↥net.plants, (balancedUtilizationVec net N qOut p) ^ 2 := by
  rw [balancedUtilizationMetric_def, Fintype.sum_prod_type, ← Finset.sum_coe_sort N]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_coe_sort net.plants]; rfl

/-- **Rotated second-order cone epigraph reformulation of `balancedUtilizationMetric`**. -/
theorem balancedUtilizationMetric_le_iff_mem_rotatedSecondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qOut : ℤ → S → ℝ) (t : ℝ) :
    balancedUtilizationMetric net N qOut ≤ t ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
          WithLp.toLp 2 (balancedUtilizationVec net N qOut)) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (↥N × ↥net.plants)) := by
  rw [balancedUtilizationMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_rotatedSecondOrderCone (balancedUtilizationVec net N qOut) t

/-- **Lorentz second-order cone epigraph reformulation of `balancedUtilizationMetric`**. -/
theorem balancedUtilizationMetric_le_iff_mem_secondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qOut : ℤ → S → ℝ) (t : ℝ) :
    balancedUtilizationMetric net N qOut ≤ t ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (↥N × ↥net.plants))
          (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
            WithLp.toLp 2 (balancedUtilizationVec net N qOut))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (↥N × ↥net.plants))) := by
  rw [balancedUtilizationMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_secondOrderCone (balancedUtilizationVec net N qOut) t

/-- Residual vector on `↥N × ↥net.plants` for `balancedOutflowMetric`. -/
noncomputable def balancedOutflowVec (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) (p : ↥N × ↥net.plants) : ℝ :=
  ((N.card : ℝ) * qOut p.1.1 p.2.1 - ∑ l ∈ N, qOut l p.2.1) / net.plantFlowMax p.2.1

/-- Definitional equality for `balancedOutflowVec`. -/
theorem balancedOutflowVec_def (net : SewerNetwork S) (N : Finset ℤ) (qOut : ℤ → S → ℝ) :
    balancedOutflowVec net N qOut = fun p ↦
      ((N.card : ℝ) * qOut p.1.1 p.2.1 - ∑ l ∈ N, qOut l p.2.1) / net.plantFlowMax p.2.1 := rfl

@[simp, grind =] theorem balancedOutflowVec_apply (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) (p : ↥N × ↥net.plants) :
    balancedOutflowVec net N qOut p =
      ((N.card : ℝ) * qOut p.1.1 p.2.1 - ∑ l ∈ N, qOut l p.2.1) / net.plantFlowMax p.2.1 := rfl

/-- `balancedOutflowMetric` equals the sum of squares of `balancedOutflowVec`. -/
theorem balancedOutflowMetric_eq_sum_sq (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) :
    balancedOutflowMetric net N qOut =
      ∑ p : ↥N × ↥net.plants, (balancedOutflowVec net N qOut p) ^ 2 := by
  rw [balancedOutflowMetric_def, Fintype.sum_prod_type, ← Finset.sum_coe_sort N]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_coe_sort net.plants]; rfl

/-- **Rotated second-order cone epigraph reformulation of `balancedOutflowMetric`**. -/
theorem balancedOutflowMetric_le_iff_mem_rotatedSecondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qOut : ℤ → S → ℝ) (t : ℝ) :
    balancedOutflowMetric net N qOut ≤ t ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
          WithLp.toLp 2 (balancedOutflowVec net N qOut)) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (↥N × ↥net.plants)) := by
  rw [balancedOutflowMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_rotatedSecondOrderCone (balancedOutflowVec net N qOut) t

/-- **Lorentz second-order cone epigraph reformulation of `balancedOutflowMetric`**. -/
theorem balancedOutflowMetric_le_iff_mem_secondOrderCone (net : SewerNetwork S)
    (N : Finset ℤ) (qOut : ℤ → S → ℝ) (t : ℝ) :
    balancedOutflowMetric net N qOut ≤ t ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (↥N × ↥net.plants))
          (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), t),
            WithLp.toLp 2 (balancedOutflowVec net N qOut))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (↥N × ↥net.plants))) := by
  rw [balancedOutflowMetric_eq_sum_sq]
  exact sq_sum_le_iff_mem_secondOrderCone (balancedOutflowVec net N qOut) t

end SecondOrderConeEpigraph

/-! ### 5. Zero-Variance Characterizations -/

section ZeroVariance

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Zero-variance characterization of `balancedUtilizationMetric`**: under strictly positive
plant capacities `0 < net.plantFlowMax i`, `balancedUtilizationMetric net N qOut = 0` iff every
plant uses the same capacity fraction at each period `n ∈ N`. -/
theorem balancedUtilizationMetric_eq_zero_iff (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) (hMax : ∀ i ∈ net.plants, 0 < net.plantFlowMax i) :
    balancedUtilizationMetric net N qOut = 0 ↔
      ∀ n ∈ N, ∀ i ∈ net.plants,
        qOut n i / net.plantFlowMax i =
          (∑ j ∈ net.plants, qOut n j) / (∑ j ∈ net.plants, net.plantFlowMax j) := by
  rw [balancedUtilizationMetric_def,
    Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
  refine ⟨fun h n hn i hi ↦ ?_, fun h n hn ↦ ?_⟩
  · have hn0 := h n hn
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hn0
    have hne : net.plantFlowMax i ≠ 0 := (hMax i hi).ne'
    have hsq := sq_eq_zero_iff.mp (hn0 i hi)
    rw [div_sub' hne, div_eq_zero_iff, or_iff_left hne, sub_eq_zero] at hsq
    exact (div_eq_iff hne).mpr (by rw [mul_comm]; exact hsq)
  · exact Finset.sum_eq_zero fun i hi ↦ sq_eq_zero_iff.mpr (sub_eq_zero.mpr (h n hn i hi))

/-- Proportional-outflow characterization of zero balanced utilization under `0 < plantFlowMax`. -/
theorem balancedUtilizationMetric_eq_zero_iff_exists_ratio (net : SewerNetwork S)
    (N : Finset ℤ) (qOut : ℤ → S → ℝ) (hMax : ∀ i ∈ net.plants, 0 < net.plantFlowMax i) :
    balancedUtilizationMetric net N qOut = 0 ↔
      ∀ n ∈ N, ∃ c : ℝ, ∀ i ∈ net.plants, qOut n i = c * net.plantFlowMax i := by
  rw [balancedUtilizationMetric_eq_zero_iff net N qOut hMax]
  refine ⟨fun h n hn ↦ ⟨(∑ j ∈ net.plants, qOut n j) / (∑ j ∈ net.plants, net.plantFlowMax j),
    fun i hi ↦ (div_eq_iff (hMax i hi).ne').mp (h n hn i hi)⟩, fun h n hn i hi ↦ ?_⟩
  obtain ⟨c, hc⟩ := h n hn
  have hSumPos : 0 < ∑ j ∈ net.plants, net.plantFlowMax j :=
    Finset.sum_pos (fun j hj ↦ hMax j hj) ⟨i, hi⟩
  have hnum : ∑ j ∈ net.plants, qOut n j = c * ∑ j ∈ net.plants, net.plantFlowMax j := by
    rw [Finset.sum_congr rfl fun j hj ↦ hc j hj, Finset.mul_sum]
  rw [hc i hi, hnum, mul_div_cancel_right₀ _ (hMax i hi).ne', mul_div_cancel_right₀ _ hSumPos.ne']

/-- **Zero-variance characterization of `balancedOutflowMetric`**: under `0 < net.plantFlowMax i`
and `N.Nonempty`, `balancedOutflowMetric net N qOut = 0` iff every plant effluent rate `qOut n i`
equals its temporal mean `(∑ l ∈ N, qOut l i) / N.card`. -/
theorem balancedOutflowMetric_eq_zero_iff (net : SewerNetwork S) (N : Finset ℤ)
    (qOut : ℤ → S → ℝ) (hMax : ∀ i ∈ net.plants, 0 < net.plantFlowMax i) (hN : N.Nonempty) :
    balancedOutflowMetric net N qOut = 0 ↔
      ∀ i ∈ net.plants, ∀ n ∈ N, qOut n i = (∑ l ∈ N, qOut l i) / (N.card : ℝ) := by
  have hCardPos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN.card_pos
  rw [balancedOutflowMetric_def,
    Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
  refine ⟨fun h i hi n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hn0 := h n hn
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hn0
    have hsub0 : (N.card : ℝ) * qOut n i - ∑ l ∈ N, qOut l i = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp (hn0 i hi))).resolve_right (hMax i hi).ne'
    exact (eq_div_iff hCardPos.ne').mpr (by rw [mul_comm]; exact sub_eq_zero.mp hsub0)
  · refine Finset.sum_eq_zero fun i hi ↦ sq_eq_zero_iff.mpr (div_eq_zero_iff.mpr (Or.inl ?_))
    exact sub_eq_zero.mpr (by rw [mul_comm]; exact (eq_div_iff hCardPos.ne').mp (h i hi n hn))

end ZeroVariance

/-! ### 6. Combined MPC Objectives and Non-Degenerate Sample Witness -/

section CombinedObjectives

/-- Nonnegative penalty weights combining the Section 2.5 metrics into `\mathcal{F}`. -/
@[ext]
structure ObjectiveWeights (r : ℕ) where
  /-- Penalty weight on `floodingMetric`. -/ wFlood : ℝ
  /-- Penalty weight on `csoMetric`. -/ wCSO : ℝ
  /-- Penalty weight on `linearPollutantReleaseMetric`. -/ wPR : ℝ
  /-- Penalty weight on `regulationViolationMetric`. -/ wRV : ℝ
  /-- Penalty weight on `actuationSlopeMetric`. -/ wSlope : ℝ
  /-- Penalty weight on `actuationCurvatureMetric`. -/ wCurv : ℝ
  /-- Penalty weight on `finalVolumeMetric`. -/ wFinalVol : ℝ
  /-- Penalty weight on `totalVolumeMetric`. -/ wTotalVol : ℝ
  /-- Penalty weight on `balancedUtilizationMetric`. -/ wBalUtil : ℝ
  /-- Penalty weight on `balancedOutflowMetric`. -/ wBalOut : ℝ
  /-- Species reward weights `w_{\mathrm{MG}}` on `microbialGrowthMetric`. -/ wMG : Fin r → ℝ
  /-- Nonnegativity of `wFlood`. -/ wFlood_nonneg : 0 ≤ wFlood
  /-- Nonnegativity of `wCSO`. -/ wCSO_nonneg : 0 ≤ wCSO
  /-- Nonnegativity of `wPR`. -/ wPR_nonneg : 0 ≤ wPR
  /-- Nonnegativity of `wRV`. -/ wRV_nonneg : 0 ≤ wRV
  /-- Nonnegativity of `wSlope`. -/ wSlope_nonneg : 0 ≤ wSlope
  /-- Nonnegativity of `wCurv`. -/ wCurv_nonneg : 0 ≤ wCurv
  /-- Nonnegativity of `wFinalVol`. -/ wFinalVol_nonneg : 0 ≤ wFinalVol
  /-- Nonnegativity of `wTotalVol`. -/ wTotalVol_nonneg : 0 ≤ wTotalVol
  /-- Nonnegativity of `wBalUtil`. -/ wBalUtil_nonneg : 0 ≤ wBalUtil
  /-- Nonnegativity of `wBalOut`. -/ wBalOut_nonneg : 0 ≤ wBalOut
  /-- Nonnegativity of each microbial growth weight `wMG k`. -/ wMG_nonneg : ∀ k, 0 ≤ wMG k

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Combined objective for the conventional volume-based flow controller (`F`), omitting
pollutant release, regulation violation, and microbial growth. -/
noncomputable def flowTotalObjective {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (tLast : ℤ) (w : ObjectiveWeights r)
    (x : (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) × (ℤ → S → ℝ)) : ℝ :=
  w.wFlood * floodingMetric net N δ x.1 + w.wCSO * csoMetric net N x.2.1 +
    w.wSlope * actuationSlopeMetric net N x.2.2.2.1 +
    w.wCurv * actuationCurvatureMetric net N x.2.2.2.1 +
    w.wFinalVol * finalVolumeMetric net tLast x.2.2.2.2 +
    w.wTotalVol * totalVolumeMetric net N x.2.2.2.2 +
    w.wBalUtil * balancedUtilizationMetric net N x.2.2.1 +
    w.wBalOut * balancedOutflowMetric net N x.2.2.1

/-- Unfolding equation for `flowTotalObjective`. -/
theorem flowTotalObjective_def {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (tLast : ℤ) (w : ObjectiveWeights r)
    (x : (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) × (ℤ → S → ℝ)) :
    flowTotalObjective net N δ tLast w x =
      w.wFlood * floodingMetric net N δ x.1 + w.wCSO * csoMetric net N x.2.1 +
        w.wSlope * actuationSlopeMetric net N x.2.2.2.1 +
        w.wCurv * actuationCurvatureMetric net N x.2.2.2.1 +
        w.wFinalVol * finalVolumeMetric net tLast x.2.2.2.2 +
        w.wTotalVol * totalVolumeMetric net N x.2.2.2.2 +
        w.wBalUtil * balancedUtilizationMetric net N x.2.2.1 +
        w.wBalOut * balancedOutflowMetric net N x.2.2.1 := rfl

@[simp, grind =] theorem flowTotalObjective_apply {r : ℕ} (net : SewerNetwork S)
    (N : Finset ℤ) (δ : ℝ) (tLast : ℤ) (w : ObjectiveWeights r)
    (qF qCSO qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ) (V : ℤ → S → ℝ) :
    flowTotalObjective net N δ tLast w (qF, qCSO, qOut, qPipe, V) =
      w.wFlood * floodingMetric net N δ qF + w.wCSO * csoMetric net N qCSO +
        w.wSlope * actuationSlopeMetric net N qPipe +
        w.wCurv * actuationCurvatureMetric net N qPipe +
        w.wFinalVol * finalVolumeMetric net tLast V +
        w.wTotalVol * totalVolumeMetric net N V +
        w.wBalUtil * balancedUtilizationMetric net N qOut +
        w.wBalOut * balancedOutflowMetric net N qOut := rfl

/-- Combined objective `\mathcal{F}(Q, V, \xi, T)` for the convex pollution-based MPC (`FC`),
extending `flowTotalObjective` with linearized pollutant release, regulation violation, and
subtracted microbial growth. -/
noncomputable def mpcTotalObjective {m r : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (tLast : ℤ) (w : ObjectiveWeights r) (wPRVec wRVVec : Fin m → ℝ)
    (ξMax : S → Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ)
    (x : (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) ×
      (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) × (ℤ → S → Fin r → ℝ)) : ℝ :=
  flowTotalObjective net N δ tLast w (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1) +
    w.wPR * linearPollutantReleaseMetric net N wPRVec x.2.2.1 ξHat +
    w.wRV * regulationViolationMetric net N wRVVec ξMax x.2.2.2.2.2.1 -
    microbialGrowthMetric net N w.wMG x.2.2.2.2.2.2

/-- Unfolding equation for `mpcTotalObjective`. -/
theorem mpcTotalObjective_def {m r : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (tLast : ℤ) (w : ObjectiveWeights r) (wPRVec wRVVec : Fin m → ℝ)
    (ξMax : S → Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ)
    (x : (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) ×
      (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) × (ℤ → S → Fin r → ℝ)) :
    mpcTotalObjective net N δ tLast w wPRVec wRVVec ξMax ξHat x =
      flowTotalObjective net N δ tLast w (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1) +
        w.wPR * linearPollutantReleaseMetric net N wPRVec x.2.2.1 ξHat +
        w.wRV * regulationViolationMetric net N wRVVec ξMax x.2.2.2.2.2.1 -
        microbialGrowthMetric net N w.wMG x.2.2.2.2.2.2 := rfl

@[simp, grind =] theorem mpcTotalObjective_apply {m r : ℕ} (net : SewerNetwork S)
    (N : Finset ℤ) (δ : ℝ) (tLast : ℤ) (w : ObjectiveWeights r)
    (wPRVec wRVVec : Fin m → ℝ) (ξMax : S → Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ)
    (qF qCSO qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ) (V : ℤ → S → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (T : ℤ → S → Fin r → ℝ) :
    mpcTotalObjective net N δ tLast w wPRVec wRVVec ξMax ξHat
        (qF, qCSO, qOut, qPipe, V, ξ, T) =
      flowTotalObjective net N δ tLast w (qF, qCSO, qOut, qPipe, V) +
        w.wPR * linearPollutantReleaseMetric net N wPRVec qOut ξHat +
        w.wRV * regulationViolationMetric net N wRVVec ξMax ξ -
        microbialGrowthMetric net N w.wMG T := rfl

private lemma convexOn_scale_proj {E F : Type*} [AddCommMonoid E] [SMul ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : F → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ConvexOn ℝ Set.univ f) (p : E → F)
    (hp_add : ∀ x y, p (x + y) = p x + p y) (hp_smul : ∀ r : ℝ, ∀ x, p (r • x) = r • p x) :
    ConvexOn ℝ Set.univ (fun x ↦ c * f (p x)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ ↦ Set.mem_univ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [hp_add, hp_smul, hp_smul]
  calc c * f (a • p x + b • p y)
      ≤ c * (a • f (p x) + b • f (p y)) :=
        mul_le_mul_of_nonneg_left (hf.2 trivial trivial ha hb hab) hc
    _ = a • (c * f (p x)) + b • (c * f (p y)) := by simp only [smul_eq_mul]; ring

/-- Joint convexity of `flowTotalObjective` on `Set.univ`. -/
theorem convexOn_flowTotalObjective {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (tLast : ℤ) (w : ObjectiveWeights r) :
    ConvexOn ℝ Set.univ (flowTotalObjective net N δ tLast w) := by
  let E := (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) × (ℤ → S → ℝ)
  have h1 := convexOn_scale_proj (E := E) w.wFlood_nonneg (convexOn_floodingMetric net N δ)
    (fun x ↦ x.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h2 := convexOn_scale_proj (E := E) w.wCSO_nonneg (convexOn_csoMetric net N)
    (fun x ↦ x.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h3 := convexOn_scale_proj (E := E) w.wSlope_nonneg (convexOn_actuationSlopeMetric net N)
    (fun x ↦ x.2.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h4 := convexOn_scale_proj (E := E) w.wCurv_nonneg (convexOn_actuationCurvatureMetric net N)
    (fun x ↦ x.2.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h5 := convexOn_scale_proj (E := E) w.wFinalVol_nonneg (convexOn_finalVolumeMetric net tLast)
    (fun x ↦ x.2.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h6 := convexOn_scale_proj (E := E) w.wTotalVol_nonneg (convexOn_totalVolumeMetric net N)
    (fun x ↦ x.2.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h7 := convexOn_scale_proj (E := E) w.wBalUtil_nonneg
    (convexOn_balancedUtilizationMetric net N) (fun x ↦ x.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h8 := convexOn_scale_proj (E := E) w.wBalOut_nonneg (convexOn_balancedOutflowMetric net N)
    (fun x ↦ x.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have heq : flowTotalObjective net N δ tLast w = (((((((fun x : E ↦
      w.wFlood * floodingMetric net N δ x.1) + (fun x ↦ w.wCSO * csoMetric net N x.2.1)) +
      (fun x ↦ w.wSlope * actuationSlopeMetric net N x.2.2.2.1)) +
      (fun x ↦ w.wCurv * actuationCurvatureMetric net N x.2.2.2.1)) +
      (fun x ↦ w.wFinalVol * finalVolumeMetric net tLast x.2.2.2.2)) +
      (fun x ↦ w.wTotalVol * totalVolumeMetric net N x.2.2.2.2)) +
      (fun x ↦ w.wBalUtil * balancedUtilizationMetric net N x.2.2.1)) +
      (fun x ↦ w.wBalOut * balancedOutflowMetric net N x.2.2.1) := rfl
  rw [heq]
  exact ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8

/-- Joint continuity of `flowTotalObjective` in `(qF, qCSO, qOut, qPipe, V)`. -/
@[fun_prop] theorem continuous_flowTotalObjective {r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (δ : ℝ) (tLast : ℤ) (w : ObjectiveWeights r) :
    Continuous (flowTotalObjective net N δ tLast w) := by
  let E := (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) × (ℤ → S → ℝ)
  rw [show flowTotalObjective net N δ tLast w = fun x : E ↦
      w.wFlood * floodingMetric net N δ x.1 + w.wCSO * csoMetric net N x.2.1 +
        w.wSlope * actuationSlopeMetric net N x.2.2.2.1 +
        w.wCurv * actuationCurvatureMetric net N x.2.2.2.1 +
        w.wFinalVol * finalVolumeMetric net tLast x.2.2.2.2 +
        w.wTotalVol * totalVolumeMetric net N x.2.2.2.2 +
        w.wBalUtil * balancedUtilizationMetric net N x.2.2.1 +
        w.wBalOut * balancedOutflowMetric net N x.2.2.1 from
    funext fun x ↦ flowTotalObjective_def net N δ tLast w x]
  have hqOut : Continuous (fun x : E ↦ x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hqPipe : Continuous (fun x : E ↦ x.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hV : Continuous (fun x : E ↦ x.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact (((((((continuous_const.mul ((continuous_floodingMetric net N δ).comp continuous_fst)).add
    (continuous_const.mul ((continuous_csoMetric net N).comp
      (continuous_fst.comp continuous_snd)))).add
    (continuous_const.mul ((continuous_actuationSlopeMetric net N).comp hqPipe))).add
    (continuous_const.mul ((continuous_actuationCurvatureMetric net N).comp hqPipe))).add
    (continuous_const.mul ((continuous_finalVolumeMetric net tLast).comp hV))).add
    (continuous_const.mul ((continuous_totalVolumeMetric net N).comp hV))).add
    (continuous_const.mul ((continuous_balancedUtilizationMetric net N).comp hqOut))).add
    (continuous_const.mul ((continuous_balancedOutflowMetric net N).comp hqOut))

/-- Joint convexity of `mpcTotalObjective` on `Set.univ` whenever `0 ≤ wRVVec c` for all `c`. -/
theorem convexOn_mpcTotalObjective {m r : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (tLast : ℤ) (w : ObjectiveWeights r) (wPRVec : Fin m → ℝ)
    {wRVVec : Fin m → ℝ} (hwRV : ∀ c, 0 ≤ wRVVec c)
    (ξMax : S → Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ) :
    ConvexOn ℝ Set.univ (mpcTotalObjective net N δ tLast w wPRVec wRVVec ξMax ξHat) := by
  let E := (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) ×
    (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) × (ℤ → S → Fin r → ℝ)
  have hflow : ConvexOn ℝ Set.univ (fun x : E ↦
      flowTotalObjective net N δ tLast w (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)) := by
    simpa only [one_mul] using convexOn_scale_proj (E := E) zero_le_one
      (convexOn_flowTotalObjective net N δ tLast w)
      (fun x ↦ (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hPR := convexOn_scale_proj (E := E) w.wPR_nonneg
    (convexOn_linearPollutantReleaseMetric net N wPRVec ξHat)
    (fun x ↦ x.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hRV := convexOn_scale_proj (E := E) w.wRV_nonneg
    (convexOn_regulationViolationMetric net N hwRV ξMax)
    (fun x ↦ x.2.2.2.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hMG : ConvexOn ℝ Set.univ (fun x : E ↦
      -microbialGrowthMetric net N w.wMG x.2.2.2.2.2.2) := by
    simpa only [one_mul, Pi.neg_apply] using convexOn_scale_proj (E := E) zero_le_one
      (concaveOn_microbialGrowthMetric net N w.wMG).neg
      (fun x ↦ x.2.2.2.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [show mpcTotalObjective net N δ tLast w wPRVec wRVVec ξMax ξHat = (((fun x : E ↦
      flowTotalObjective net N δ tLast w (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)) +
      (fun x ↦ w.wPR * linearPollutantReleaseMetric net N wPRVec x.2.2.1 ξHat)) +
      (fun x ↦ w.wRV * regulationViolationMetric net N wRVVec ξMax x.2.2.2.2.2.1)) +
      (fun x ↦ -microbialGrowthMetric net N w.wMG x.2.2.2.2.2.2) from by
    ext x; rw [mpcTotalObjective_def]; simp only [Pi.add_apply]; ring]
  exact ((hflow.add hPR).add hRV).add hMG

/-- Joint continuity of `mpcTotalObjective` in `(qF, qCSO, qOut, qPipe, V, ξ, T)`. -/
@[fun_prop] theorem continuous_mpcTotalObjective {m r : ℕ} (net : SewerNetwork S)
    (N : Finset ℤ) (δ : ℝ) (tLast : ℤ) (w : ObjectiveWeights r)
    (wPRVec wRVVec : Fin m → ℝ) (ξMax : S → Fin m → ℝ) (ξHat : ℤ → S → Fin m → ℝ) :
    Continuous (mpcTotalObjective net N δ tLast w wPRVec wRVVec ξMax ξHat) := by
  let E := (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → ℝ) × (ℤ → S × S → ℝ) ×
    (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) × (ℤ → S → Fin r → ℝ)
  rw [show mpcTotalObjective net N δ tLast w wPRVec wRVVec ξMax ξHat = fun x : E ↦
      flowTotalObjective net N δ tLast w (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1) +
        w.wPR * linearPollutantReleaseMetric net N wPRVec x.2.2.1 ξHat +
        w.wRV * regulationViolationMetric net N wRVVec ξMax x.2.2.2.2.2.1 -
        microbialGrowthMetric net N w.wMG x.2.2.2.2.2.2 from
    funext fun x ↦ mpcTotalObjective_def net N δ tLast w wPRVec wRVVec ξMax ξHat x]
  have hqOut : Continuous (fun x : E ↦ x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hflow : Continuous (fun x : E ↦ (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (hqOut.prodMk ((continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd)))))))
  have hξ : Continuous (fun x : E ↦ x.2.2.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hT : Continuous (fun x : E ↦ x.2.2.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact ((((continuous_flowTotalObjective net N δ tLast w).comp hflow).add
    (continuous_const.mul ((continuous_linearPollutantReleaseMetric net N wPRVec ξHat).comp
      hqOut))).add
    (continuous_const.mul ((continuous_regulationViolationMetric net N wRVVec ξMax).comp
      hξ))).sub ((continuous_microbialGrowthMetric net N w.wMG).comp hT)

/-- Concrete non-degenerate `ObjectiveWeights` instance with positive weights for `r = 2`. -/
def sampleObjectiveWeights : ObjectiveWeights 2 where
  wFlood := 100
  wCSO := 50
  wPR := 10
  wRV := 20
  wSlope := 2
  wCurv := 3
  wFinalVol := 4
  wTotalVol := 1
  wBalUtil := 5
  wBalOut := 6
  wMG := ![2, 3]
  wFlood_nonneg := by norm_num
  wCSO_nonneg := by norm_num
  wPR_nonneg := by norm_num
  wRV_nonneg := by norm_num
  wSlope_nonneg := by norm_num
  wCurv_nonneg := by norm_num
  wFinalVol_nonneg := by norm_num
  wTotalVol_nonneg := by norm_num
  wBalUtil_nonneg := by norm_num
  wBalOut_nonneg := by norm_num
  wMG_nonneg := fun k ↦ by fin_cases k <;> norm_num

/-- Concrete evaluation witness for `flowTotalObjective` on `sampleThreeTankNetwork`. -/
theorem sampleThreeTankNetwork_flowTotalObjective_eval :
    let N : Finset ℤ := {1, 2}
    let qF : ℤ → Fin 3 → ℝ := fun n i ↦ if i = 0 then (n : ℝ) else 0
    let qCSO : ℤ → Fin 3 → ℝ := fun _ i ↦ if i = 2 then 3 else 0
    let qOut : ℤ → Fin 3 → ℝ := fun n i ↦ if i = 2 then if n = 1 then 10 else 20 else 0
    let qPipe : ℤ → Fin 3 × Fin 3 → ℝ := fun n e ↦
      if e = (1, 2) then if n = 1 then 4 else if n = 2 then 12 else 0 else 0
    let V : ℤ → Fin 3 → ℝ := fun n i ↦ if i = 0 then 10 else if i = 1 then (n : ℝ) else 500
    flowTotalObjective sampleThreeTankNetwork N 5 2 sampleObjectiveWeights
      (qF, qCSO, qOut, qPipe, V) = 78187 / 25 := by
  intro N qF qCSO qOut qPipe V
  have hAct : sampleThreeTankNetwork.actuators = {(1, 2)} := rfl
  have hMax2 : sampleThreeTankNetwork.plantFlowMax 2 = 50 := rfl
  have h12 : (1 : ℤ) ≠ 2 := by decide
  have hFlood : floodingMetric sampleThreeTankNetwork N 5 qF = 15 := by
    rw [floodingMetric_def, sampleThreeTankNetwork_virtualTanks,
      Finset.sum_pair h12, Finset.sum_singleton]; simp [qF]; norm_num
  have hCSO : csoMetric sampleThreeTankNetwork N qCSO = 6 := by
    rw [csoMetric_def, sampleThreeTankNetwork_plants,
      Finset.sum_pair h12, Finset.sum_singleton]; simp [qCSO]; norm_num
  have hSlope : actuationSlopeMetric sampleThreeTankNetwork N qPipe = 80 := by
    rw [actuationSlopeMetric_def, hAct, Finset.sum_pair h12, Finset.sum_singleton]
    simp [qPipe]; norm_num
  have hCurv : actuationCurvatureMetric sampleThreeTankNetwork N qPipe = 32 := by
    rw [actuationCurvatureMetric_def, hAct, Finset.sum_pair h12, Finset.sum_singleton]
    simp [qPipe]; norm_num
  have hFinal : finalVolumeMetric sampleThreeTankNetwork 2 V = 12 := by
    rw [finalVolumeMetric_def, sampleThreeTankNetwork_nonPlantTanks,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [V]; norm_num
  have hTotal : totalVolumeMetric sampleThreeTankNetwork N V = 1023 := by
    rw [totalVolumeMetric_def, Finset.sum_pair h12, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [V]; norm_num
  have hBalUtil : balancedUtilizationMetric sampleThreeTankNetwork N qOut = 0 := by
    rw [balancedUtilizationMetric_def, sampleThreeTankNetwork_plants,
      Finset.sum_pair h12, Finset.sum_singleton]; norm_num
  have hBalOut : balancedOutflowMetric sampleThreeTankNetwork N qOut = 2 / 25 := by
    rw [balancedOutflowMetric_def, sampleThreeTankNetwork_plants]
    dsimp only [N]
    simp_rw [Finset.sum_pair h12, Finset.sum_singleton, hMax2]
    simp only [Finset.card_pair h12, qOut, ↓reduceIte]
    norm_num
  have hW : sampleObjectiveWeights.wFlood = 100 ∧ sampleObjectiveWeights.wCSO = 50 ∧
      sampleObjectiveWeights.wSlope = 2 ∧ sampleObjectiveWeights.wCurv = 3 ∧
      sampleObjectiveWeights.wFinalVol = 4 ∧ sampleObjectiveWeights.wTotalVol = 1 ∧
      sampleObjectiveWeights.wBalUtil = 5 ∧ sampleObjectiveWeights.wBalOut = 6 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [flowTotalObjective_apply, hFlood, hCSO, hSlope, hCurv, hFinal, hTotal, hBalUtil, hBalOut,
    hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.1,
    hW.2.2.2.2.2.2.2]
  norm_num

/-- Concrete evaluation witness for `mpcTotalObjective` on `sampleThreeTankNetwork`. -/
theorem sampleThreeTankNetwork_mpcTotalObjective_eval :
    let N : Finset ℤ := {1, 2}
    let qF : ℤ → Fin 3 → ℝ := fun n i ↦ if i = 0 then (n : ℝ) else 0
    let qCSO : ℤ → Fin 3 → ℝ := fun _ i ↦ if i = 2 then 3 else 0
    let qOut : ℤ → Fin 3 → ℝ := fun n i ↦ if i = 2 then if n = 1 then 10 else 20 else 0
    let qPipe : ℤ → Fin 3 × Fin 3 → ℝ := fun n e ↦
      if e = (1, 2) then if n = 1 then 4 else if n = 2 then 12 else 0 else 0
    let V : ℤ → Fin 3 → ℝ := fun n i ↦ if i = 0 then 10 else if i = 1 then (n : ℝ) else 500
    let ξ : ℤ → Fin 3 → Fin 1 → ℝ := fun n _ _ ↦ if n = 1 then 4 else 6
    let T : ℤ → Fin 3 → Fin 2 → ℝ := fun _ _ k ↦ if k = 0 then 1 else 2
    let wPRVec : Fin 1 → ℝ := ![1]
    let wRVVec : Fin 1 → ℝ := ![2]
    let ξMax : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 5
    let ξHat : ℤ → Fin 3 → Fin 1 → ℝ := fun n _ _ ↦ if n = 1 then 4 else 5
    mpcTotalObjective sampleThreeTankNetwork N 5 2 sampleObjectiveWeights
      wPRVec wRVVec ξMax ξHat (qF, qCSO, qOut, qPipe, V, ξ, T) = -85813 / 25 := by
  intro N qF qCSO qOut qPipe V ξ T wPRVec wRVVec ξMax ξHat
  have hVol2 : sampleThreeTankNetwork.plantVol 2 = 500 := rfl
  have hW : sampleObjectiveWeights.wPR = 10 ∧ sampleObjectiveWeights.wRV = 20 ∧
      sampleObjectiveWeights.wMG 0 = 2 ∧ sampleObjectiveWeights.wMG 1 = 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h12 : (1 : ℤ) ≠ 2 := by decide
  have hFlow : flowTotalObjective sampleThreeTankNetwork N 5 2 sampleObjectiveWeights
      (qF, qCSO, qOut, qPipe, V) = 78187 / 25 :=
    sampleThreeTankNetwork_flowTotalObjective_eval
  have hPR : linearPollutantReleaseMetric sampleThreeTankNetwork N wPRVec qOut ξHat = 140 := by
    rw [linearPollutantReleaseMetric_def, Fin.sum_univ_one, sampleThreeTankNetwork_plants,
      Finset.sum_pair h12, Finset.sum_singleton]; simp [wPRVec, qOut, ξHat]; norm_num
  have hRV : regulationViolationMetric sampleThreeTankNetwork N wRVVec ξMax ξ = 2 := by
    rw [regulationViolationMetric_def, Fin.sum_univ_one, sampleThreeTankNetwork_plants,
      Finset.sum_pair h12, Finset.sum_singleton]; simp [wRVVec, ξ, ξMax]; norm_num
  have hMG :
      microbialGrowthMetric sampleThreeTankNetwork N sampleObjectiveWeights.wMG T = 8000 := by
    rw [microbialGrowthMetric_def, Fin.sum_univ_two, sampleThreeTankNetwork_plants]
    dsimp only [N]
    simp_rw [Finset.sum_pair h12, Finset.sum_singleton, hVol2]
    simp only [hW.2.2.1, hW.2.2.2, T, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  rw [mpcTotalObjective_apply, hFlow, hPR, hRV, hMG, hW.1, hW.2.1]
  norm_num

end CombinedObjectives

end Papers.arxiv_2510_03918
