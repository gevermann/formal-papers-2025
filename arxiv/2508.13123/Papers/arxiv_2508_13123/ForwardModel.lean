module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Forward Dynamical System for Acute HIV Infection

This module formalizes the three-compartment acute HIV-1 dynamical system, its Euclidean state
carrier and base-10 logarithmic observation scale, physiological rate and immune-response control
admissibility sets, global well-posedness via weighted Picard contraction, strict compartment
positivity, and control-independent invariant box bounds in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13123.StateVec`, `Papers.arxiv_2508_13123.mkStateVec`: the Euclidean
  state carrier $\mathbb{R}^3$ representing
  $(u_1(t), u_2(t), u_3(t))^\top = (T(t), I(t), V(t))^\top$, together with coordinate/norm
  estimates `Papers.arxiv_2508_13123.coord_le_norm`,
  `Papers.arxiv_2508_13123.norm_le_sum_abs`, and continuity helper
  `Papers.arxiv_2508_13123.continuousOn_mkStateVec_comp`.
* `Papers.arxiv_2508_13123.log10`: base-10 logarithm $\log_{10}(x) = \ln(x)/\ln(10)$ used in the
  clinical observation functional, with monotonicity `Papers.arxiv_2508_13123.strictMonoOn_log10`,
  derivative `Papers.arxiv_2508_13123.hasDerivAt_log10`, and Lipschitz bound
  `Papers.arxiv_2508_13123.abs_log10_sub_le`.
* `Papers.arxiv_2508_13123.HIVRates`, `Papers.arxiv_2508_13123.IsPhysiologicalRates`:
  biological rate parameters $(s, \mu, \beta_1, \beta_2, c, \rho)$ and strict positivity mixin.
* `Papers.arxiv_2508_13123.table1Rates`, `Papers.arxiv_2508_13123.table1DeathRate`,
  `Papers.arxiv_2508_13123.paperInitState`: baseline rate parameters, death rate, and initial
  state from the clinical benchmark setup.
* `Papers.arxiv_2508_13123.IsAdmissibleDeathRate`,
  `Papers.arxiv_2508_13123.admissibleControlSet`,
  `Papers.arxiv_2508_13123.IsAdmissibleInitState`: admissibility predicates and the convex
  compact-interval immune-response control set $M_E = \{E \in C([0, T]) \mid E(t) \in [1, 10]\}$.
* `Papers.arxiv_2508_13123.hivVectorField`, `Papers.arxiv_2508_13123.IsForwardSolution`,
  `Papers.arxiv_2508_13123.exists_global_ode_on_Icc`: right-hand side of the nonlinear 3-ODE
  forward model, its initial-value problem on $[0, T]$, and the reusable weighted Picard global ODE
  solver on $[0, T]$.
* `Papers.arxiv_2508_13123.hivStateBound`, `Papers.arxiv_2508_13123.forwardTrajectory`,
  `Papers.arxiv_2508_13123.existsUnique_forwardSolution_on_Icc`: control-independent upper bound
  $M$ and the unique global forward trajectory on $[0, T]$, together with strict positivity and
  uniform positive lower and upper bounds across nonnegative continuous controls.

## Source correspondence

* Section 2, `\label{inidata_new}`: compartment model for $(T, I, V)$ ->
  `hivVectorField`, `IsForwardSolution`.
* Section 2, Table 1 and Section 8: baseline parameters and initial state
  $(1125000, 0, 1)^\top$ -> `table1Rates`, `table1DeathRate`, `paperInitState`.
* Section 2, `\label{ode}`: vector form on
  $\Omega_t = [0, T]$ -> `StateVec`, `mkStateVec`, `hivVectorField`, `forwardTrajectory`.
* Section 2, `\label{6.1}`: admissible immune-response control set $M_E$ -> `admissibleControlSet`,
  `convex_admissibleControlSet`.
* Section 3, `\label{6.4b}` and Section 4, `\label{Tikh_f0}`: total CD4+ T-cell
  and virion observation channels $u_1 + u_2 > 0$, $u_3 > 0$, and base-10 logarithm $\log_{10}$ ->
  `forwardTrajectory_tcell_sum_pos`, `forwardTrajectory_two_pos`, `log10`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_13123

/-! ### 1. Three-Dimensional Euclidean State Carrier and Base-10 Logarithm -/

/-- Three-dimensional Euclidean state space $\mathbb{R}^3$ representing the populations
$(u_1, u_2, u_3)^\top = (T, I, V)^\top$ of uninfected CD4+ T-cells, infected CD4+ T-cells, and
free virions. -/
abbrev StateVec : Type := EuclideanSpace ℝ (Fin 3)

/-- Constructs a three-component Euclidean state vector $(u_1, u_2, u_3)^\top \in \mathbb{R}^3$. -/
noncomputable def mkStateVec (u₁ u₂ u₃ : ℝ) : StateVec :=
  WithLp.toLp 2 ![u₁, u₂, u₃]

/-- Explicit unfolding of `mkStateVec` in terms of `WithLp.toLp`. -/
theorem mkStateVec_def (u₁ u₂ u₃ : ℝ) : mkStateVec u₁ u₂ u₃ = WithLp.toLp 2 ![u₁, u₂, u₃] := rfl

@[simp, grind =]
theorem mkStateVec_zero (u₁ u₂ u₃ : ℝ) : mkStateVec u₁ u₂ u₃ 0 = u₁ := rfl

@[simp, grind =]
theorem mkStateVec_one (u₁ u₂ u₃ : ℝ) : mkStateVec u₁ u₂ u₃ 1 = u₂ := rfl

@[simp, grind =]
theorem mkStateVec_two (u₁ u₂ u₃ : ℝ) : mkStateVec u₁ u₂ u₃ 2 = u₃ := rfl

@[simp]
theorem mkStateVec_zero_zero_zero : mkStateVec 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp]
theorem mkStateVec_eta (u : StateVec) : mkStateVec (u 0) (u 1) (u 2) = u := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem mkStateVec_add (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    mkStateVec a₁ a₂ a₃ + mkStateVec b₁ b₂ b₃ =
      mkStateVec (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by ext i; fin_cases i <;> rfl

@[simp]
theorem mkStateVec_sub (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    mkStateVec a₁ a₂ a₃ - mkStateVec b₁ b₂ b₃ =
      mkStateVec (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) := by ext i; fin_cases i <;> rfl

@[simp]
theorem mkStateVec_neg (a₁ a₂ a₃ : ℝ) :
    -mkStateVec a₁ a₂ a₃ = mkStateVec (-a₁) (-a₂) (-a₃) := by ext i; fin_cases i <;> rfl

@[simp]
theorem mkStateVec_smul (c a₁ a₂ a₃ : ℝ) :
    c • mkStateVec a₁ a₂ a₃ = mkStateVec (c * a₁) (c * a₂) (c * a₃) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem inner_mkStateVec (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    ⟪mkStateVec a₁ a₂ a₃, mkStateVec b₁ b₂ b₃⟫_ℝ = a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Squared Euclidean norm of any state vector $u \in \mathbb{R}^3$ as the sum of squared
coordinates. -/
theorem norm_sq_stateVec (u : StateVec) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem norm_sq_mkStateVec (a₁ a₂ a₃ : ℝ) :
    ‖mkStateVec a₁ a₂ a₃‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by rw [norm_sq_stateVec]; simp

/-- Each coordinate of $u \in \mathbb{R}^3$ is bounded in absolute value by the Euclidean norm
$\|u\|$. -/
theorem coord_le_norm (u : StateVec) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have hsq : |u i| ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_stateVec, sq_abs]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg u)).2

/-- The Euclidean norm of $u \in \mathbb{R}^3$ is bounded by the $\ell^1$ sum of its three
coordinate magnitudes. -/
theorem norm_le_sum_abs (u : StateVec) : ‖u‖ ≤ |u 0| + |u 1| + |u 2| := by
  have hsum : 0 ≤ |u 0| + |u 1| + |u 2| := by positivity
  have hsq : ‖u‖ ^ 2 ≤ (|u 0| + |u 1| + |u 2|) ^ 2 := by
    rw [norm_sq_stateVec]
    nlinarith [sq_abs (u 0), sq_abs (u 1), sq_abs (u 2),
      abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2)]
  exact (abs_le_of_sq_le_sq' hsq hsum).2

private lemma continuous_coord (i : Fin 3) : Continuous (fun u : StateVec ↦ u i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma hasDerivWithinAt_coord_of {u : ℝ → StateVec} {v : StateVec} {s : Set ℝ} {r : ℝ}
    (h : HasDerivWithinAt u v s r) (i : Fin 3) :
    HasDerivWithinAt (fun τ ↦ u τ i) (v i) s r :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt r h

private lemma hasDerivAt_coord_of {u : ℝ → StateVec} {v : StateVec} {r : ℝ}
    (h : HasDerivAt u v r) (i : Fin 3) : HasDerivAt (fun τ ↦ u τ i) (v i) r :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt r h

/-- Continuity of `x ↦ mkStateVec (f₁ x) (f₂ x) (f₃ x)` from continuity of its three component
functions. -/
theorem continuous_mkStateVec_comp {X : Type*} [TopologicalSpace X]
    {f₁ f₂ f₃ : X → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun x ↦ mkStateVec (f₁ x) (f₂ x) (f₃ x)) := by
  have hpi : Continuous (fun x (i : Fin 3) ↦ ![f₁ x, f₂ x, f₃ x] i) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · simpa using h₁
    · simpa using h₂
    · simpa using h₃
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

/-- Continuity on a subset `s` of `x ↦ mkStateVec (f₁ x) (f₂ x) (f₃ x)` from `ContinuousOn` of its
three component functions. -/
theorem continuousOn_mkStateVec_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    {f₁ f₂ f₃ : X → ℝ} (h₁ : ContinuousOn f₁ s) (h₂ : ContinuousOn f₂ s)
    (h₃ : ContinuousOn f₃ s) :
    ContinuousOn (fun x ↦ mkStateVec (f₁ x) (f₂ x) (f₃ x)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at h₁ h₂ h₃ ⊢
  exact continuous_mkStateVec_comp h₁ h₂ h₃

/-- Base-10 logarithm $\log_{10}(x) = \ln(x) / \ln(10)$ used in the clinical viral-load and T-cell
observation misfit functional. -/
noncomputable def log10 (x : ℝ) : ℝ := Real.log x / Real.log 10

/-- Explicit unfolding of `log10` as `Real.log x / Real.log 10`. -/
theorem log10_def (x : ℝ) : log10 x = Real.log x / Real.log 10 := rfl

@[simp]
theorem log10_one : log10 1 = 0 := by simp [log10]

/-- Strict monotonicity of `log10` on the positive half-line $(0, \infty)$. -/
theorem strictMonoOn_log10 : StrictMonoOn log10 (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

/-- For $x > 0$, $\log_{10}(x) > 0$ holds if and only if $1 < x$. -/
theorem log10_pos_iff {x : ℝ} (hx : 0 < x) : 0 < log10 x ↔ 1 < x := by
  rw [← log10_one]
  exact strictMonoOn_log10.lt_iff_lt (Set.mem_Ioi.2 zero_lt_one) (Set.mem_Ioi.2 hx)

/-- Nonnegativity $\log_{10}(x) \ge 0$ for all $x \ge 1$. -/
theorem log10_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log10 x := by
  rw [← log10_one]
  exact strictMonoOn_log10.monotoneOn (Set.mem_Ioi.2 zero_lt_one)
    (Set.mem_Ioi.2 (zero_lt_one.trans_le hx)) hx

/-- Continuity of `log10` on $(0, \infty)$. -/
theorem continuousOn_log10 : ContinuousOn log10 (Set.Ioi 0) :=
  ContinuousOn.div_const (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx) (Real.log 10)

/-- Derivative $\frac{d}{dx}\log_{10}(x) = \frac{1}{x \ln 10}$ at any nonzero $x \ne 0$. -/
theorem hasDerivAt_log10 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt log10 (1 / (x * Real.log 10)) x := by
  have h : x⁻¹ / Real.log 10 = 1 / (x * Real.log 10) := by rw [inv_eq_one_div, div_div]
  exact h ▸ (Real.hasDerivAt_log hx).div_const (Real.log 10)

private lemma log10_sub_le_of_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hab : a ≤ b) :
    log10 b - log10 a ≤ (b - a) / (m * Real.log 10) := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let c := m * Real.log 10
  have hc_pos : 0 < c := mul_pos hm hlog10
  let g : ℝ → ℝ := fun t ↦ (t - a) / c - log10 t
  have hg_mono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) ?_
      (f' := fun t ↦ 1 / c - 1 / (t * Real.log 10)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · refine (((continuous_id.sub continuous_const).div_const c).continuousOn).sub ?_
      exact continuousOn_log10.mono (fun r hr ↦ hm.trans_le (ha.trans hr.1))
    · rw [interior_Icc] at ht
      have ht_pos : 0 < t := hm.trans_le (ha.trans ht.1.le)
      have hd1 : HasDerivAt (fun r ↦ (r - a) / c) (1 / c) t := by
        simpa [one_div] using ((hasDerivAt_id t).sub_const a).div_const c
      exact (hd1.sub (hasDerivAt_log10 ht_pos.ne')).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hmt : c ≤ t * Real.log 10 :=
        mul_le_mul_of_nonneg_right (ha.trans ht.1.le) hlog10.le
      exact sub_nonneg.2 (one_div_le_one_div_of_le hc_pos hmt)
  have hle := hg_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [g, c] at hle
  rw [sub_self, zero_div] at hle
  linarith

/-- Global Lipschitz estimate $|\log_{10} x - \log_{10} y| \le |x - y| / (m \ln 10)$ on
$[m, \infty)$ for any $m > 0$. -/
theorem abs_log10_sub_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |log10 x - log10 y| ≤ |x - y| / (m * Real.log 10) := by
  rcases le_total x y with hxy | hyx
  · have hnn : 0 ≤ log10 y - log10 x :=
      sub_nonneg.2 (strictMonoOn_log10.monotoneOn (hm.trans_le hx) (hm.trans_le hy) hxy)
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact log10_sub_le_of_le hm hx hxy
  · have hnn : 0 ≤ log10 x - log10 y :=
      sub_nonneg.2 (strictMonoOn_log10.monotoneOn (hm.trans_le hy) (hm.trans_le hx) hyx)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.2 hyx)]
    exact log10_sub_le_of_le hm hy hyx

/-! ### 2. Model Rate Parameters, Admissibility Sets, and Clinical Benchmark Data -/

/-- Constant biological rate parameters $(s, \mu, \beta_1, \beta_2, c, \rho)$ of the acute HIV-1
compartmental model. -/
@[ext]
structure HIVRates where
  /-- Inflow production rate $s$ of uninfected CD4+ T-cells. -/
  s : ℝ
  /-- Natural death rate $\mu$ of uninfected CD4+ T-cells. -/
  μ : ℝ
  /-- Virus infectivity rate $\beta_1$ for uninfected target T-cells. -/
  β₁ : ℝ
  /-- Rate $\beta_2$ of viral decline upon infection of target T-cells. -/
  β₂ : ℝ
  /-- Natural clearance rate $c$ of free viral particles. -/
  c : ℝ
  /-- Viral production rate $\rho$ per infected CD4+ T-cell. -/
  ρ : ℝ

/-- Mixin asserting that all six rate constants in `HIVRates` are strictly positive. -/
class IsPhysiologicalRates (P : HIVRates) : Prop where
  /-- Strictly positive T-cell inflow rate $s > 0$. -/
  s_pos : 0 < P.s
  /-- Strictly positive natural T-cell death rate $\mu > 0$. -/
  μ_pos : 0 < P.μ
  /-- Strictly positive T-cell infection rate $\beta_1 > 0$. -/
  β₁_pos : 0 < P.β₁
  /-- Strictly positive virion loss rate on infection $\beta_2 > 0$. -/
  β₂_pos : 0 < P.β₂
  /-- Strictly positive viral clearance rate $c > 0$. -/
  c_pos : 0 < P.c
  /-- Strictly positive virion burst/production rate $\rho > 0$. -/
  ρ_pos : 0 < P.ρ

/-- Characterization of `IsPhysiologicalRates` as the conjunction of positivity of all six rates. -/
theorem isPhysiologicalRates_iff (P : HIVRates) :
    IsPhysiologicalRates P ↔
      0 < P.s ∧ 0 < P.μ ∧ 0 < P.β₁ ∧ 0 < P.β₂ ∧ 0 < P.c ∧ 0 < P.ρ :=
  ⟨fun h ↦ ⟨h.s_pos, h.μ_pos, h.β₁_pos, h.β₂_pos, h.c_pos, h.ρ_pos⟩,
   fun ⟨hs, hμ, hβ₁, hβ₂, hc, hρ⟩ ↦ ⟨hs, hμ, hβ₁, hβ₂, hc, hρ⟩⟩

/-- Baseline biological rate parameters for acute HIV-1 infection:
$s = 10^4$, $\mu = 0.01$, $\beta_1 = \beta_2 = 2.4 \times 10^{-8}$, $c = 2.4$, $\rho = 10^3$. -/
noncomputable def table1Rates : HIVRates where
  s := 10 ^ 4
  μ := 1 / 100
  β₁ := 24 / 10 ^ 9
  β₂ := 24 / 10 ^ 9
  c := 12 / 5
  ρ := 10 ^ 3

/-- The baseline rate parameter dataset satisfies strict physiological positivity. -/
instance instIsPhysiologicalRatesTable1 : IsPhysiologicalRates table1Rates where
  s_pos := by norm_num [table1Rates]
  μ_pos := by norm_num [table1Rates]
  β₁_pos := by norm_num [table1Rates]
  β₂_pos := by norm_num [table1Rates]
  c_pos := by norm_num [table1Rates]
  ρ_pos := by norm_num [table1Rates]

/-- Baseline death rate $d = 0.26\,\mathrm{day}^{-1}$ of infected CD4+ T-cells. -/
noncomputable def table1DeathRate : ℝ := 26 / 100

/-- The baseline infected-cell death rate $d = 0.26$ is strictly positive. -/
theorem table1DeathRate_pos : 0 < table1DeathRate := by norm_num [table1DeathRate]

/-- Baseline clinical initial state $u^0 = (1125000, 0, 1)^\top$ (in units per milliliter). -/
noncomputable def paperInitState : StateVec := mkStateVec 1125000 0 1

/-- Unfolding lemma for `paperInitState`. -/
theorem paperInitState_def : paperInitState = mkStateVec 1125000 0 1 := rfl

@[simp]
theorem paperInitState_zero : paperInitState 0 = 1125000 := rfl

@[simp]
theorem paperInitState_one : paperInitState 1 = 0 := rfl

@[simp]
theorem paperInitState_two : paperInitState 2 = 1 := rfl

/-- The initial uninfected CD4+ T-cell count in `paperInitState` is strictly positive. -/
theorem paperInitState_zero_pos : 0 < paperInitState 0 := by norm_num

/-- The initial viral load in `paperInitState` is strictly positive. -/
theorem paperInitState_two_pos : 0 < paperInitState 2 := by norm_num

/-- A time-dependent infected-cell death-rate profile $d : \mathbb{R} \to \mathbb{R}$ is admissible
on $[0, T]$ if it is continuous and strictly positive throughout $[0, T]$. -/
def IsAdmissibleDeathRate (T : ℝ) (d : ℝ → ℝ) : Prop :=
  ContinuousOn d (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, 0 < d t

/-- Explicit definition of `IsAdmissibleDeathRate`. -/
theorem isAdmissibleDeathRate_def (T : ℝ) (d : ℝ → ℝ) :
    IsAdmissibleDeathRate T d = (ContinuousOn d (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, 0 < d t) := rfl

@[simp]
theorem isAdmissibleDeathRate_iff (T : ℝ) (d : ℝ → ℝ) :
    IsAdmissibleDeathRate T d ↔ ContinuousOn d (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, 0 < d t :=
  Iff.rfl

/-- Any positive constant death rate defines an admissible death-rate profile on $[0, T]$. -/
theorem isAdmissibleDeathRate_const (T : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    IsAdmissibleDeathRate T (fun _ ↦ d₀) := ⟨continuousOn_const, fun _ _ ↦ hd₀⟩

/-- Set $M_E$ of admissible CTL immune-response control functions on $[0, T]$: continuous functions
taking values in the compact interval $[1, 10]$. -/
def admissibleControlSet (T : ℝ) : Set (ℝ → ℝ) :=
  { E | ContinuousOn E (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Icc (1 : ℝ) 10 }

/-- Explicit unfolding of `admissibleControlSet`. -/
theorem admissibleControlSet_def (T : ℝ) :
    admissibleControlSet T =
      { E | ContinuousOn E (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Icc (1 : ℝ) 10 } := rfl

@[simp, grind =]
theorem mem_admissibleControlSet_iff {T : ℝ} {E : ℝ → ℝ} :
    E ∈ admissibleControlSet T ↔
      ContinuousOn E (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, E t ∈ Set.Icc (1 : ℝ) 10 := Iff.rfl

/-- Continuity on $[0, T]$ of any control in `admissibleControlSet T`. -/
theorem continuousOn_of_mem_admissibleControlSet {T : ℝ} {E : ℝ → ℝ}
    (hE : E ∈ admissibleControlSet T) : ContinuousOn E (Set.Icc 0 T) := hE.1

/-- Uniform lower bound $1 \le E(t)$ for any admissible control $E \in M_E$ on $[0, T]$. -/
theorem one_le_of_mem_admissibleControlSet {T : ℝ} {E : ℝ → ℝ}
    (hE : E ∈ admissibleControlSet T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : 1 ≤ E t := (hE.2 t ht).1

/-- Uniform upper bound $E(t) \le 10$ for any admissible control $E \in M_E$ on $[0, T]$. -/
theorem le_ten_of_mem_admissibleControlSet {T : ℝ} {E : ℝ → ℝ}
    (hE : E ∈ admissibleControlSet T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : E t ≤ 10 := (hE.2 t ht).2

/-- Strict positivity $0 < E(t)$ for any admissible control $E \in M_E$ on $[0, T]$. -/
theorem pos_of_mem_admissibleControlSet {T : ℝ} {E : ℝ → ℝ}
    (hE : E ∈ admissibleControlSet T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : 0 < E t :=
  lt_of_lt_of_le zero_lt_one (one_le_of_mem_admissibleControlSet hE ht)

/-- Any constant control with value $c \in [1, 10]$ belongs to `admissibleControlSet T`. -/
theorem const_mem_admissibleControlSet (T : ℝ) {c : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 10) :
    (fun _ ↦ c) ∈ admissibleControlSet T := ⟨continuousOn_const, fun _ _ ↦ hc⟩

/-- The admissible immune-response control set $M_E$ is a convex subset of
$\mathbb{R}^{\mathbb{R}}$. -/
theorem convex_admissibleControlSet (T : ℝ) : Convex ℝ (admissibleControlSet T) := by
  intro E₁ hE₁ E₂ hE₂ a b ha hb hab
  refine ⟨(hE₁.1.const_smul a).add (hE₂.1.const_smul b), fun t ht ↦ ?_⟩
  exact convex_Icc (1 : ℝ) 10 (hE₁.2 t ht) (hE₂.2 t ht) ha hb hab

/-- Physiological admissibility of an initial state $u_0 = (T^0, I^0, V^0)^\top$: strictly positive
uninfected T-cells and viral load, and nonnegative infected T-cells. -/
def IsAdmissibleInitState (u₀ : StateVec) : Prop := 0 < u₀ 0 ∧ 0 ≤ u₀ 1 ∧ 0 < u₀ 2

/-- Explicit definition of `IsAdmissibleInitState`. -/
theorem isAdmissibleInitState_def (u₀ : StateVec) :
    IsAdmissibleInitState u₀ = (0 < u₀ 0 ∧ 0 ≤ u₀ 1 ∧ 0 < u₀ 2) := rfl

@[simp]
theorem isAdmissibleInitState_iff (u₀ : StateVec) :
    IsAdmissibleInitState u₀ ↔ 0 < u₀ 0 ∧ 0 ≤ u₀ 1 ∧ 0 < u₀ 2 := Iff.rfl

/-- The clinical initial condition `paperInitState` satisfies `IsAdmissibleInitState`. -/
theorem isAdmissibleInitState_paperInitState : IsAdmissibleInitState paperInitState := by
  simp [IsAdmissibleInitState]

/-! ### 3. Acute HIV Three-Compartment ODE Vector Field and Solution Predicate -/

/-- Right-hand side vector field $f(t, u, E)$ of the three-compartment acute HIV-1 dynamical
system. -/
noncomputable def hivVectorField (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u : StateVec) : StateVec :=
  mkStateVec
    (P.s - P.β₁ * u 0 * u 2 - P.μ * u 0)
    (P.β₁ * u 0 * u 2 - d t * E t * u 1)
    (P.ρ * u 1 - P.β₂ * u 0 * u 2 - P.c * u 2)

/-- Unfolding lemma for `hivVectorField`. -/
theorem hivVectorField_def (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u : StateVec) :
    hivVectorField P d E t u =
      mkStateVec
        (P.s - P.β₁ * u 0 * u 2 - P.μ * u 0)
        (P.β₁ * u 0 * u 2 - d t * E t * u 1)
        (P.ρ * u 1 - P.β₂ * u 0 * u 2 - P.c * u 2) := rfl

@[simp, grind =]
theorem hivVectorField_zero (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u : StateVec) :
    hivVectorField P d E t u 0 = P.s - P.β₁ * u 0 * u 2 - P.μ * u 0 := rfl

@[simp, grind =]
theorem hivVectorField_one (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u : StateVec) :
    hivVectorField P d E t u 1 = P.β₁ * u 0 * u 2 - d t * E t * u 1 := rfl

@[simp, grind =]
theorem hivVectorField_two (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u : StateVec) :
    hivVectorField P d E t u 2 = P.ρ * u 1 - P.β₂ * u 0 * u 2 - P.c * u 2 := rfl

/-- Cancellation of the bilinear infection term $\beta_1 u_1 u_3$ in the total CD4+ T-cell rate of
change $f_1 + f_2 = s - \mu u_1 - d(t) E(t) u_2$. -/
theorem hivVectorField_tcell_sum (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u : StateVec) :
    hivVectorField P d E t u 0 + hivVectorField P d E t u 1 =
      P.s - P.μ * u 0 - d t * E t * u 1 := by simp; ring

/-- Joint continuity of $(t, u) \mapsto f(t, u, E(t))$ on $[0, T] \times \mathbb{R}^3$ when $d$ and
$E$ are continuous on $[0, T]$. -/
theorem continuousOn_hivVectorField (P : HIVRates) {T : ℝ} {d E : ℝ → ℝ}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × StateVec ↦ hivVectorField P d E p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have hu (i : Fin 3) : ContinuousOn (fun p : ℝ × StateVec ↦ p.2 i) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((continuous_coord i).comp continuous_snd).continuousOn
  have hd' : ContinuousOn (fun p : ℝ × StateVec ↦ d p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hd.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hE' : ContinuousOn (fun p : ℝ × StateVec ↦ E p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hE.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  exact continuousOn_mkStateVec_comp
    ((continuousOn_const.sub ((continuousOn_const.mul (hu 0)).mul (hu 2))).sub
      (continuousOn_const.mul (hu 0)))
    (((continuousOn_const.mul (hu 0)).mul (hu 2)).sub ((hd'.mul hE').mul (hu 1)))
    (((continuousOn_const.mul (hu 1)).sub ((continuousOn_const.mul (hu 0)).mul (hu 2))).sub
      (continuousOn_const.mul (hu 2)))

/-- Explicit local Lipschitz constant for `hivVectorField` on the closed ball
$\{u \mid \|u\| \le R\}$ when $|d(t)| \le d_{\max}$ and $|E(t)| \le E_{\max}$. -/
def hivLocalLipConst (P : HIVRates) (dMax eMax R : ℝ) : ℝ :=
  2 * (2 * |P.β₁| + |P.β₂|) * max R 0 + |P.μ| + |P.ρ| + |P.c| + max dMax 0 * max eMax 0 + 1

/-- Explicit unfolding of `hivLocalLipConst`. -/
theorem hivLocalLipConst_def (P : HIVRates) (dMax eMax R : ℝ) :
    hivLocalLipConst P dMax eMax R =
      2 * (2 * |P.β₁| + |P.β₂|) * max R 0 + |P.μ| + |P.ρ| + |P.c| + max dMax 0 * max eMax 0 + 1 :=
  rfl

/-- Strict positivity of `hivLocalLipConst`. -/
theorem hivLocalLipConst_pos (P : HIVRates) (dMax eMax R : ℝ) :
    0 < hivLocalLipConst P dMax eMax R := by unfold hivLocalLipConst; positivity

/-- Local Lipschitz estimate for `hivVectorField` on the bounded ball $\{u \mid \|u\| \le R\}$. -/
theorem norm_hivVectorField_sub_le (P : HIVRates) {d E : ℝ → ℝ} {t dMax eMax R : ℝ}
    (hd : |d t| ≤ dMax) (hE : |E t| ≤ eMax) {u v : StateVec} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖hivVectorField P d E t u - hivVectorField P d E t v‖ ≤
      hivLocalLipConst P dMax eMax R * ‖u - v‖ := by
  have hR : 0 ≤ max R 0 := le_max_right R 0
  have hu2 : |u 2| ≤ max R 0 := (coord_le_norm u 2).trans (hu.trans (le_max_left R 0))
  have hv0 : |v 0| ≤ max R 0 := (coord_le_norm v 0).trans (hv.trans (le_max_left R 0))
  have hd0 : |u 0 - v 0| ≤ ‖u - v‖ := coord_le_norm (u - v) 0
  have hd1 : |u 1 - v 1| ≤ ‖u - v‖ := coord_le_norm (u - v) 1
  have hd2 : |u 2 - v 2| ≤ ‖u - v‖ := coord_le_norm (u - v) 2
  have hbilin : |u 0 * u 2 - v 0 * v 2| ≤ 2 * max R 0 * ‖u - v‖ := by
    have heq : u 0 * u 2 - v 0 * v 2 = (u 0 - v 0) * u 2 + v 0 * (u 2 - v 2) := by ring
    rw [heq]
    have hadd := abs_add_le ((u 0 - v 0) * u 2) (v 0 * (u 2 - v 2))
    rw [abs_mul, abs_mul] at hadd
    linarith [mul_le_mul hd0 hu2 (abs_nonneg _) (norm_nonneg _),
      mul_le_mul hv0 hd2 (abs_nonneg _) hR]
  have hc0 : |(hivVectorField P d E t u - hivVectorField P d E t v) 0| ≤
      (2 * |P.β₁| * max R 0 + |P.μ|) * ‖u - v‖ := by
    have heq : (hivVectorField P d E t u - hivVectorField P d E t v) 0 =
        -(P.β₁ * (u 0 * u 2 - v 0 * v 2)) - P.μ * (u 0 - v 0) := by simp [PiLp.sub_apply]; ring
    rw [heq]
    have h1 := abs_sub (-(P.β₁ * (u 0 * u 2 - v 0 * v 2))) (P.μ * (u 0 - v 0))
    simp only [abs_neg, abs_mul] at h1
    linarith [mul_le_mul_of_nonneg_left hbilin (abs_nonneg P.β₁),
      mul_le_mul_of_nonneg_left hd0 (abs_nonneg P.μ)]
  have hdE : |d t * E t| ≤ max dMax 0 * max eMax 0 := by
    rw [abs_mul]
    exact mul_le_mul (hd.trans (le_max_left _ _)) (hE.trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hc1 : |(hivVectorField P d E t u - hivVectorField P d E t v) 1| ≤
      (2 * |P.β₁| * max R 0 + max dMax 0 * max eMax 0) * ‖u - v‖ := by
    have heq : (hivVectorField P d E t u - hivVectorField P d E t v) 1 =
        P.β₁ * (u 0 * u 2 - v 0 * v 2) - (d t * E t) * (u 1 - v 1) := by
      simp [PiLp.sub_apply]; ring
    rw [heq]
    have h1 := abs_sub (P.β₁ * (u 0 * u 2 - v 0 * v 2)) ((d t * E t) * (u 1 - v 1))
    rw [abs_mul, abs_mul] at h1
    linarith [mul_le_mul_of_nonneg_left hbilin (abs_nonneg P.β₁),
      mul_le_mul hdE hd1 (abs_nonneg _) (by positivity)]
  have hc2 : |(hivVectorField P d E t u - hivVectorField P d E t v) 2| ≤
      (|P.ρ| + 2 * |P.β₂| * max R 0 + |P.c|) * ‖u - v‖ := by
    have heq : (hivVectorField P d E t u - hivVectorField P d E t v) 2 =
        P.ρ * (u 1 - v 1) - P.β₂ * (u 0 * u 2 - v 0 * v 2) - P.c * (u 2 - v 2) := by
      simp [PiLp.sub_apply]; ring
    rw [heq]
    have h1 := abs_sub (P.ρ * (u 1 - v 1) - P.β₂ * (u 0 * u 2 - v 0 * v 2)) (P.c * (u 2 - v 2))
    have h2 := abs_sub (P.ρ * (u 1 - v 1)) (P.β₂ * (u 0 * u 2 - v 0 * v 2))
    simp only [abs_mul] at h1 h2
    linarith [mul_le_mul_of_nonneg_left hd1 (abs_nonneg P.ρ),
      mul_le_mul_of_nonneg_left hbilin (abs_nonneg P.β₂),
      mul_le_mul_of_nonneg_left hd2 (abs_nonneg P.c)]
  calc ‖hivVectorField P d E t u - hivVectorField P d E t v‖
      ≤ |(hivVectorField P d E t u - hivVectorField P d E t v) 0| +
          |(hivVectorField P d E t u - hivVectorField P d E t v) 1| +
          |(hivVectorField P d E t u - hivVectorField P d E t v) 2| := norm_le_sum_abs _
    _ ≤ (hivLocalLipConst P dMax eMax R - 1) * ‖u - v‖ := by unfold hivLocalLipConst; linarith
    _ ≤ hivLocalLipConst P dMax eMax R * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]

/-- `LipschitzOnWith` formulation of the local Lipschitz property of `hivVectorField` on closed
balls $\{u \mid \|u\| \le R\}$. -/
theorem lipschitzOnWith_hivVectorField (P : HIVRates) {d E : ℝ → ℝ} {t dMax eMax R : ℝ}
    (hd : |d t| ≤ dMax) (hE : |E t| ≤ eMax) :
    LipschitzOnWith (Real.toNNReal (hivLocalLipConst P dMax eMax R))
      (hivVectorField P d E t) { u : StateVec | ‖u‖ ≤ R } := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (hivLocalLipConst_pos P dMax eMax R).le]
  exact norm_hivVectorField_sub_le P hd hE hu hv

/-- Predicate stating that $u : \mathbb{R} \to \mathbb{R}^3$ solves the forward acute HIV initial
value problem on $[0, T]$ with initial state $u(0) = u_0$. -/
def IsForwardSolution (P : HIVRates) (d E : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (u : ℝ → StateVec) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (hivVectorField P d E t (u t)) (Set.Icc 0 T) t

/-- Explicit definition of `IsForwardSolution`. -/
theorem isForwardSolution_def (P : HIVRates) (d E : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (u : ℝ → StateVec) :
    IsForwardSolution P d E u₀ T u =
      (u 0 = u₀ ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (hivVectorField P d E t (u t)) (Set.Icc 0 T) t) :=
  rfl

@[simp]
theorem isForwardSolution_iff (P : HIVRates) (d E : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (u : ℝ → StateVec) :
    IsForwardSolution P d E u₀ T u ↔
      u 0 = u₀ ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (hivVectorField P d E t (u t)) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Any forward solution on $[0, T]$ is continuous on $[0, T]$. -/
theorem IsForwardSolution.continuousOn {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec} {T : ℝ}
    {u : ℝ → StateVec} (hu : IsForwardSolution P d E u₀ T u) :
    ContinuousOn u (Set.Icc 0 T) := fun t ht ↦ (hu.2 t ht).continuousWithinAt

/-- Any forward solution on $[0, T]$ has a two-sided derivative on the open interval $(0, T)$. -/
theorem IsForwardSolution.hasDerivAt {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec} {T : ℝ}
    {u : ℝ → StateVec} (hu : IsForwardSolution P d E u₀ T u) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt u (hivVectorField P d E t (u t)) t :=
  (hu.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Coordinatewise `HasDerivWithinAt` on $[0, T]$ for a forward solution. -/
theorem IsForwardSolution.hasDerivWithinAt_coord {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec}
    {T : ℝ} {u : ℝ → StateVec} (hu : IsForwardSolution P d E u₀ T u) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ u r i) (hivVectorField P d E t (u t) i) (Set.Icc 0 T) t :=
  hasDerivWithinAt_coord_of (hu.2 t ht) i

/-- Coordinatewise `HasDerivAt` on $(0, T)$ for a forward solution. -/
theorem IsForwardSolution.hasDerivAt_coord {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec} {T : ℝ}
    {u : ℝ → StateVec} (hu : IsForwardSolution P d E u₀ T u) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun r ↦ u r i) (hivVectorField P d E t (u t) i) t :=
  hasDerivAt_coord_of (hu.hasDerivAt ht) i

/-- Continuity of $s \mapsto f(s, u(s), E(s))$ along any continuous state curve $u$ on
$[0, T]$. -/
theorem continuousOn_hivVectorField_along (P : HIVRates) {T : ℝ} {d E : ℝ → ℝ}
    {u : ℝ → StateVec} (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ hivVectorField P d E s (u s)) (Set.Icc 0 T) :=
  (continuousOn_hivVectorField P hd hE).comp (continuousOn_id.prodMk hu)
    (fun _ hs ↦ ⟨hs, trivial⟩)

/-- Every forward solution on $[0, T]$ satisfies the Volterra integral equation
$u(t) = u_0 + \int_0^t f(s, u(s), E(s))\,ds$. -/
theorem IsForwardSolution.eq_add_integral {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec} {T : ℝ}
    {u : ℝ → StateVec} (hd : ContinuousOn d (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hu : IsForwardSolution P d E u₀ T u) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    u t = u₀ + ∫ s in (0 : ℝ)..t, hivVectorField P d E s (u s) := by
  have hF := continuousOn_hivVectorField_along P hd hE hu.continuousOn
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu.continuousOn.mono hsub) (fun s hs ↦ hu.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((hF.mono hsub).intervalIntegrable_of_Icc ht.1)
  rw [hftc, hu.1]; abel

/-- Equivalence between `IsForwardSolution` on $[0, T]$ ($T \ge 0$) and continuity on $[0, T]$
together with the integral equation $u(t) = u_0 + \int_0^t f(s, u(s), E(s))\,ds$. -/
theorem isForwardSolution_iff_integral {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec} {T : ℝ}
    (hT : 0 ≤ T) (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (u : ℝ → StateVec) :
    IsForwardSolution P d E u₀ T u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, hivVectorField P d E s (u s) := by
  constructor
  · exact fun hu ↦ ⟨hu.continuousOn, fun t ht ↦ hu.eq_add_integral hd hE ht⟩
  · rintro ⟨hu_cont, hu_int⟩
    have hF := continuousOn_hivVectorField_along P hd hE hu_cont
    let FExt : ℝ → StateVec := fun s ↦ hivVectorField P d E (Set.projIcc 0 T hT s)
      (u (Set.projIcc 0 T hT s))
    have hFExt_cont : Continuous FExt :=
      hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun s ↦ (Set.projIcc 0 T hT s).2)
    have h_agree : ∀ r ∈ Set.Icc 0 T, u r = u₀ + ∫ s in (0 : ℝ)..r, FExt s := by
      intro r hr
      rw [hu_int r hr]; congr 1
      refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
      rw [uIcc_of_le hr.1] at hs
      have hp : (Set.projIcc 0 T hT s : ℝ) = s := by
        simpa using congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans hr.2⟩)
      simp [FExt, hp]
    refine ⟨by simpa using hu_int 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
    have hprim : HasDerivAt (fun r ↦ u₀ + ∫ s in (0 : ℝ)..r, FExt s) (FExt t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hFExt_cont.intervalIntegrable 0 t)
        hFExt_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hFExt_cont.continuousAt).const_add u₀
    have hp : (Set.projIcc 0 T hT t : ℝ) = t := by
      simpa using congrArg Subtype.val (Set.projIcc_of_mem hT ht)
    have hpt : FExt t = hivVectorField P d E t (u t) := by simp [FExt, hp]
    rw [← hpt]
    exact hprim.hasDerivWithinAt.congr (fun r hr ↦ h_agree r hr) (h_agree t ht)

/-! ### 4. Global Existence, Uniqueness, Positivity, and Uniform Invariant Box -/

/-- Control-independent upper bound $M = M_{12} + M_3 + 1$ for the Euclidean norm of forward
trajectories on $[0, T]$, where $M_{12} = |u_0(0)| + |u_0(1)| + |s| T$ and
$M_3 = |u_0(2)| + |\rho| M_{12} T$. -/
def hivStateBound (P : HIVRates) (u₀ : StateVec) (T : ℝ) : ℝ :=
  let M₁₂ := |u₀ 0| + |u₀ 1| + |P.s| * T
  let M₃ := |u₀ 2| + |P.ρ| * M₁₂ * T
  M₁₂ + M₃ + 1

/-- Unfolding lemma for `hivStateBound`. -/
theorem hivStateBound_def (P : HIVRates) (u₀ : StateVec) (T : ℝ) :
    hivStateBound P u₀ T =
      (|u₀ 0| + |u₀ 1| + |P.s| * T) +
        (|u₀ 2| + |P.ρ| * (|u₀ 0| + |u₀ 1| + |P.s| * T) * T) + 1 := rfl

/-- Strict positivity of `hivStateBound` for $T \ge 0$ (in fact $1 \le \mathrm{hivStateBound}$). -/
theorem hivStateBound_pos (P : HIVRates) (u₀ : StateVec) {T : ℝ} (hT : 0 ≤ T) :
    0 < hivStateBound P u₀ T := by rw [hivStateBound_def]; positivity

/-- Global existence on $[0, T]$ ($T \ge 0$) for any continuous, uniformly state-Lipschitz
nonautonomous initial-value problem in $\mathbb{R}^3$, proved via exponentially weighted Picard
contraction on $C([0, T], \mathbb{R}^3)$. -/
theorem exists_global_ode_on_Icc {T : ℝ} (hT : 0 ≤ T) {v : ℝ → StateVec → StateVec}
    (hv_cont : ContinuousOn (fun p : ℝ × StateVec ↦ v p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    {L : ℝ} (hL : 0 < L)
    (hv_lip : ∀ t ∈ Set.Icc 0 T, ∀ x y : StateVec, ‖v t x - v t y‖ ≤ L * ‖x - y‖)
    (u₀ : StateVec) :
    ∃ u : ℝ → StateVec, Continuous u ∧ u 0 = u₀ ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t (u t)) (Set.Icc 0 T) t := by
  let vExt : ℝ → StateVec → StateVec := fun s x ↦ v (Set.projIcc 0 T hT s) x
  have hvExt_cont : Continuous (fun p : ℝ × StateVec ↦ vExt p.1 p.2) := by
    have hproj : Continuous (fun s : ℝ ↦ (Set.projIcc 0 T hT s : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := hT))
    exact hv_cont.comp_continuous ((hproj.comp continuous_fst).prodMk continuous_snd)
      (fun p ↦ ⟨(Set.projIcc 0 T hT p.1).2, trivial⟩)
  have hvExt_lip : ∀ s : ℝ, ∀ x y : StateVec, ‖vExt s x - vExt s y‖ ≤ L * ‖x - y‖ :=
    fun s x y ↦ hv_lip (Set.projIcc 0 T hT s) (Set.projIcc 0 T hT s).2 x y
  let curve : C(Set.Icc 0 T, StateVec) → ℝ → StateVec :=
    fun w s ↦ u₀ + Real.exp (2 * L * s) • w (Set.projIcc 0 T hT s)
  have hcurve_cont : ∀ w : C(Set.Icc 0 T, StateVec), Continuous (curve w) := fun w ↦
    continuous_const.add ((Real.continuous_exp.comp (by fun_prop)).smul
      (w.continuous.comp (continuous_projIcc (h := hT))))
  have hvcurve_cont : ∀ w : C(Set.Icc 0 T, StateVec),
      Continuous (fun s ↦ vExt s (curve w s)) :=
    fun w ↦ hvExt_cont.comp (continuous_id.prodMk (hcurve_cont w))
  let picardOp : C(Set.Icc 0 T, StateVec) → C(Set.Icc 0 T, StateVec) := fun w ↦
    ⟨fun t ↦ Real.exp (-(2 * L * (t : ℝ))) • ∫ s in (0 : ℝ)..(t : ℝ), vExt s (curve w s),
      (Real.continuous_exp.comp (by fun_prop)).smul
        ((intervalIntegral.continuous_primitive
          (fun a b ↦ (hvcurve_cont w).intervalIntegrable a b) 0).comp continuous_subtype_val)⟩
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) picardOp := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcast, ContinuousMap.dist_le (by positivity)]
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have hsub : (∫ s in (0 : ℝ)..(t : ℝ), vExt s (curve w₁ s)) -
        (∫ s in (0 : ℝ)..(t : ℝ), vExt s (curve w₂ s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), (vExt s (curve w₁ s) - vExt s (curve w₂ s)) :=
      (intervalIntegral.integral_sub ((hvcurve_cont w₁).intervalIntegrable 0 (t : ℝ))
        ((hvcurve_cont w₂).intervalIntegrable 0 (t : ℝ))).symm
    have hbound : ∀ s ∈ Set.Icc 0 (t : ℝ),
        ‖vExt s (curve w₁ s) - vExt s (curve w₂ s)‖ ≤
          (L * dist w₁ w₂) * Real.exp (2 * L * s) := by
      intro s _
      calc ‖vExt s (curve w₁ s) - vExt s (curve w₂ s)‖
          ≤ L * ‖curve w₁ s - curve w₂ s‖ := hvExt_lip s _ _
        _ = L * (Real.exp (2 * L * s) *
              dist (w₁ (Set.projIcc 0 T hT s)) (w₂ (Set.projIcc 0 T hT s))) := by
            simp only [curve, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), ← dist_eq_norm]
        _ ≤ L * (Real.exp (2 * L * s) * dist w₁ w₂) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (ContinuousMap.dist_apply_le_dist (Set.projIcc 0 T hT s))
                (Real.exp_pos _).le) hL.le
        _ = (L * dist w₁ w₂) * Real.exp (2 * L * s) := by ring
    have hg_cont : Continuous (fun s : ℝ ↦ (L * dist w₁ w₂) * Real.exp (2 * L * s)) := by
      fun_prop
    have hg_deriv : ∀ s ∈ uIcc 0 (t : ℝ),
        HasDerivAt (fun r : ℝ ↦ (dist w₁ w₂ / 2) * Real.exp (2 * L * r))
          ((L * dist w₁ w₂) * Real.exp (2 * L * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * L * r) (2 * L * 1) s :=
        (hasDerivAt_id s).const_mul (2 * L)
      convert hlin.exp.const_mul (dist w₁ w₂ / 2) using 1; ring
    have hdiff_cont : Continuous (fun s ↦ ‖vExt s (curve w₁ s) - vExt s (curve w₂ s)‖) :=
      (Continuous.sub (hvcurve_cont w₁) (hvcurve_cont w₂)).norm
    have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ), (vExt s (curve w₁ s) - vExt s (curve w₂ s))‖ ≤
        (dist w₁ w₂ / 2) * Real.exp (2 * L * (t : ℝ)) := by
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), (vExt s (curve w₁ s) - vExt s (curve w₂ s))‖
          ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖vExt s (curve w₁ s) - vExt s (curve w₂ s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht0
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (L * dist w₁ w₂) * Real.exp (2 * L * s) :=
            intervalIntegral.integral_mono_on ht0
              (hdiff_cont.intervalIntegrable 0 (t : ℝ))
              (hg_cont.intervalIntegrable 0 (t : ℝ)) hbound
        _ = (dist w₁ w₂ / 2) * Real.exp (2 * L * (t : ℝ)) -
              (dist w₁ w₂ / 2) * Real.exp (2 * L * 0) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
              (hg_cont.intervalIntegrable 0 (t : ℝ))
        _ ≤ (dist w₁ w₂ / 2) * Real.exp (2 * L * (t : ℝ)) := by
            have : 0 ≤ (dist w₁ w₂ / 2) * Real.exp (2 * L * 0) := by positivity
            linarith
    rw [dist_eq_norm]
    change ‖Real.exp (-(2 * L * (t : ℝ))) • (∫ s in (0 : ℝ)..(t : ℝ), vExt s (curve w₁ s)) -
      Real.exp (-(2 * L * (t : ℝ))) • (∫ s in (0 : ℝ)..(t : ℝ), vExt s (curve w₂ s))‖ ≤ _
    rw [← smul_sub, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(2 * L * (t : ℝ))) *
          ‖∫ s in (0 : ℝ)..(t : ℝ), (vExt s (curve w₁ s) - vExt s (curve w₂ s))‖
        ≤ Real.exp (-(2 * L * (t : ℝ))) * ((dist w₁ w₂ / 2) * Real.exp (2 * L * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = 1 / 2 * dist w₁ w₂ := by
          have hmul : Real.exp (-(2 * L * (t : ℝ))) *
              ((dist w₁ w₂ / 2) * Real.exp (2 * L * (t : ℝ))) =
            (dist w₁ w₂ / 2) * (Real.exp (-(2 * L * (t : ℝ))) * Real.exp (2 * L * (t : ℝ))) := by
            ring
          rw [hmul, ← Real.exp_add]; simp [div_eq_inv_mul]
  let wFix : C(Set.Icc 0 T, StateVec) := ContractingWith.fixedPoint picardOp hcontract
  have hwFix : picardOp wFix = wFix := ContractingWith.fixedPoint_isFixedPt hcontract
  let u : ℝ → StateVec := curve wFix
  have hu_int : ∀ t ∈ Set.Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, vExt s (u s) := by
    intro t ht
    have hpt := congrArg (fun w : C(Set.Icc 0 T, StateVec) ↦ w ⟨t, ht⟩) hwFix
    change Real.exp (-(2 * L * t)) • (∫ s in (0 : ℝ)..t, vExt s (u s)) = wFix ⟨t, ht⟩ at hpt
    have hp : Set.projIcc 0 T hT t = ⟨t, ht⟩ := Set.projIcc_of_mem hT ht
    simp only [u, curve, hp, ← hpt, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  refine ⟨u, hcurve_cont wFix, by simpa using hu_int 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
  have hprim : HasDerivAt (fun r ↦ u₀ + ∫ s in (0 : ℝ)..r, vExt s (u s)) (vExt t (u t)) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      ((hvcurve_cont wFix).intervalIntegrable 0 t)
      (hvcurve_cont wFix).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hvcurve_cont wFix).continuousAt).const_add u₀
  have hp : (Set.projIcc 0 T hT t : ℝ) = t := by
    simpa using congrArg Subtype.val (Set.projIcc_of_mem hT ht)
  have hvt : vExt t (u t) = v t (u t) := by simp [vExt, hp]
  rw [← hvt]
  exact hprim.hasDerivWithinAt.congr (fun r hr ↦ hu_int r hr) (hu_int t ht)

private def clamp (M x : ℝ) : ℝ := max 0 (min M x)

private lemma clamp_nonneg (M x : ℝ) : 0 ≤ clamp M x := le_max_left 0 (min M x)

private lemma clamp_le (M : ℝ) (hM : 0 ≤ M) (x : ℝ) : clamp M x ≤ M :=
  max_le hM (min_le_left M x)

private lemma clamp_of_neg (M : ℝ) {x : ℝ} (hx : x < 0) : clamp M x = 0 :=
  max_eq_left ((min_le_right M x).trans hx.le)

private lemma clamp_eq_self {M x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) : clamp M x = x := by
  rw [clamp, min_eq_right hxM, max_eq_right hx0]

private lemma abs_clamp_sub_le (M x y : ℝ) : |clamp M x - clamp M y| ≤ |x - y| := by
  have hmin : |min M x - min M y| ≤ |x - y| := by simpa using abs_min_sub_min_le_max M x M y
  have hmax : |max 0 (min M x) - max 0 (min M y)| ≤ |min M x - min M y| := by
    simpa using abs_max_sub_max_le_max 0 (min M x) 0 (min M y)
  exact hmax.trans hmin

private noncomputable def clampStateVec (M : ℝ) (u : StateVec) : StateVec :=
  mkStateVec (clamp M (u 0)) (clamp M (u 1)) (clamp M (u 2))

private lemma continuousOn_hivVectorField_clamp (P : HIVRates) (M : ℝ) {T : ℝ} {d E : ℝ → ℝ}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × StateVec ↦ hivVectorField P d E p.1 (clampStateVec M p.2))
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have hc (i : Fin 3) : ContinuousOn (fun p : ℝ × StateVec ↦ clamp M (p.2 i))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuous_const.max (continuous_const.min
      ((continuous_coord i).comp continuous_snd))).continuousOn
  have hd' : ContinuousOn (fun p : ℝ × StateVec ↦ d p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hd.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hE' : ContinuousOn (fun p : ℝ × StateVec ↦ E p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hE.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  exact continuousOn_mkStateVec_comp
    ((continuousOn_const.sub ((continuousOn_const.mul (hc 0)).mul (hc 2))).sub
      (continuousOn_const.mul (hc 0)))
    (((continuousOn_const.mul (hc 0)).mul (hc 2)).sub ((hd'.mul hE').mul (hc 1)))
    (((continuousOn_const.mul (hc 1)).sub ((continuousOn_const.mul (hc 0)).mul (hc 2))).sub
      (continuousOn_const.mul (hc 2)))

private lemma norm_clampStateVec_le {M : ℝ} (hM : 0 ≤ M) (u : StateVec) :
    ‖clampStateVec M u‖ ≤ 2 * M := by
  have hsq : ‖clampStateVec M u‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [clampStateVec, norm_sq_mkStateVec]
    nlinarith [clamp_nonneg M (u 0), clamp_le M hM (u 0),
      clamp_nonneg M (u 1), clamp_le M hM (u 1),
      clamp_nonneg M (u 2), clamp_le M hM (u 2)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma norm_clampStateVec_sub_le (M : ℝ) (u v : StateVec) :
    ‖clampStateVec M u - clampStateVec M v‖ ≤ ‖u - v‖ := by
  have hsq : ‖clampStateVec M u - clampStateVec M v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [clampStateVec, clampStateVec, mkStateVec_sub, norm_sq_mkStateVec, norm_sq_stateVec]
    have h (i : Fin 3) : (clamp M (u i) - clamp M (v i)) ^ 2 ≤ (u i - v i) ^ 2 := by
      rw [← sq_abs, ← sq_abs (u i - v i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le M (u i) (v i)) 2
    simpa [PiLp.sub_apply] using add_le_add (add_le_add (h 0) (h 1)) (h 2)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- If $f : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, T]$, starts at $f(0) \ge 0$, and has
nonnegative derivative whenever $f(r) < 0$ on $(0, T)$, then $f(t) \ge 0$ for all $t \in [0, T]$. -/
private lemma nonneg_of_deriv_nonneg_of_neg {T : ℝ} {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hf₀ : 0 ≤ f 0)
    (hf_deriv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt f (f' r) r)
    (hneg : ∀ r ∈ Set.Ioo 0 T, f r < 0 → 0 ≤ f' r) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ f t := by
  by_contra! hft
  let S : Set ℝ := Set.Icc 0 t ∩ f ⁻¹' Set.Ici 0
  have hS_closed : IsClosed S :=
    (hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, hf₀⟩
  have hSbdd : BddAbove S := ⟨t, fun r hr ↦ hr.1.2⟩
  let r₀ := sSup S
  have hr₀S : r₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hSbdd
  have hr₀_lt_t : r₀ < t :=
    lt_of_le_of_ne hr₀S.1.2 (fun heq ↦ by have : 0 ≤ f t := heq ▸ hr₀S.2; linarith)
  have hneg_on : ∀ r ∈ Set.Ioo r₀ t, f r < 0 := by
    intro r hr; by_contra! hfr
    exact absurd (le_csSup hSbdd ⟨⟨hr₀S.1.1.trans hr.1.le, hr.2.le⟩, hfr⟩) (not_le_of_gt hr.1)
  have hmono : MonotoneOn f (Set.Icc r₀ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc r₀ t)
      (hf_cont.mono (Set.Icc_subset_Icc hr₀S.1.1 ht.2)) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      exact (hf_deriv r ⟨hr₀S.1.1.trans_lt hr.1, hr.2.trans_le ht.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hr
      exact hneg r ⟨hr₀S.1.1.trans_lt hr.1, hr.2.trans_le ht.2⟩ (hneg_on r hr)
  have hle := hmono ⟨le_rfl, hr₀_lt_t.le⟩ ⟨hr₀_lt_t.le, le_rfl⟩ hr₀_lt_t.le
  have hr₀_nn : 0 ≤ f r₀ := hr₀S.2
  linarith

private lemma clamped_solution_nonneg (P : HIVRates) [IsPhysiologicalRates P] (M T : ℝ)
    (d E : ℝ → ℝ) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {u : ℝ → StateVec}
    (hu_cont : Continuous u) (hu0_eq : u 0 = u₀)
    (hu_coord : ∀ (i : Fin 3) (r : ℝ), r ∈ Set.Ioo 0 T →
      HasDerivAt (fun s ↦ u s i) (hivVectorField P d E r (clampStateVec M (u r)) i) r) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ u t 0 ∧ 0 ≤ u t 1 ∧ 0 ≤ u t 2 := by
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · refine nonneg_of_deriv_nonneg_of_neg (((continuous_coord 0).comp hu_cont).continuousOn)
      (by change 0 ≤ u 0 0; rw [hu0_eq]; exact hu₀.1.le) (hu_coord 0) (fun r _ hneg ↦ ?_) ht
    have hc0 : clamp M (u r 0) = 0 := clamp_of_neg M hneg
    simp only [clampStateVec, hivVectorField_zero, mkStateVec_zero, mkStateVec_two, hc0, mul_zero,
      zero_mul, sub_zero]
    exact (IsPhysiologicalRates.s_pos (P := P)).le
  · refine nonneg_of_deriv_nonneg_of_neg (((continuous_coord 1).comp hu_cont).continuousOn)
      (by change 0 ≤ u 0 1; rw [hu0_eq]; exact hu₀.2.1) (hu_coord 1) (fun r _ hneg ↦ ?_) ht
    have hc1 : clamp M (u r 1) = 0 := clamp_of_neg M hneg
    simp only [clampStateVec, hivVectorField_one, mkStateVec_zero, mkStateVec_one, mkStateVec_two,
      hc1, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (IsPhysiologicalRates.β₁_pos (P := P)).le
      (clamp_nonneg M (u r 0))) (clamp_nonneg M (u r 2))
  · refine nonneg_of_deriv_nonneg_of_neg (((continuous_coord 2).comp hu_cont).continuousOn)
      (by change 0 ≤ u 0 2; rw [hu0_eq]; exact hu₀.2.2.le) (hu_coord 2) (fun r _ hneg ↦ ?_) ht
    have hc2 : clamp M (u r 2) = 0 := clamp_of_neg M hneg
    simp only [clampStateVec, hivVectorField_two, mkStateVec_zero, mkStateVec_one, mkStateVec_two,
      hc2, mul_zero, sub_zero]
    exact mul_nonneg (IsPhysiologicalRates.ρ_pos (P := P)).le (clamp_nonneg M (u r 1))

private lemma clamped_solution_upper (P : HIVRates) [IsPhysiologicalRates P] (M T : ℝ)
    (hT : 0 ≤ T) (hM_pos : 0 < M) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) {u₀ : StateVec} {u : ℝ → StateVec}
    (hu_cont : Continuous u) (hu0_eq : u 0 = u₀)
    (hu_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t 0 ∧ 0 ≤ u t 1 ∧ 0 ≤ u t 2)
    (hu_coord : ∀ (i : Fin 3) (r : ℝ), r ∈ Set.Ioo 0 T →
      HasDerivAt (fun s ↦ u s i) (hivVectorField P d E r (clampStateVec M (u r)) i) r) :
    ∀ t ∈ Set.Icc 0 T,
      u t 0 + u t 1 ≤ |u₀ 0| + |u₀ 1| + |P.s| * T ∧
      u t 2 ≤ |u₀ 2| + |P.ρ| * (|u₀ 0| + |u₀ 1| + |P.s| * T) * T := by
  have hu01_le : ∀ t ∈ Set.Icc 0 T, u t 0 + u t 1 ≤ |u₀ 0| + |u₀ 1| + |P.s| * T := by
    intro t ht
    have hg_mono : MonotoneOn (fun r ↦ (u₀ 0 + u₀ 1 + P.s * r) - (u r 0 + u r 1))
        (Set.Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (((continuous_const.add (continuous_const.mul continuous_id)).sub
          (((continuous_coord 0).comp hu_cont).add
            ((continuous_coord 1).comp hu_cont))).continuousOn)
        (f' := fun r ↦ P.μ * clamp M (u r 0) + d r * E r * clamp M (u r 1))
        (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · rw [interior_Icc] at hr
        have hd_lin : HasDerivAt (fun s ↦ u₀ 0 + u₀ 1 + P.s * s) P.s r := by
          simpa using ((hasDerivAt_id r).const_mul P.s).const_add (u₀ 0 + u₀ 1)
        refine (hd_lin.sub ((hu_coord 0 r hr).add (hu_coord 1 r hr))).hasDerivWithinAt.congr_deriv
          ?_
        simp only [clampStateVec, hivVectorField_zero, hivVectorField_one, mkStateVec_zero,
          mkStateVec_one, mkStateVec_two]; ring
      · rw [interior_Icc] at hr
        have hrIcc := Set.Ioo_subset_Icc_self hr
        exact add_nonneg (mul_nonneg (IsPhysiologicalRates.μ_pos (P := P)).le
          (clamp_nonneg M (u r 0)))
          (mul_nonneg (mul_nonneg (hd.2 r hrIcc).le (hE_nn r hrIcc)) (clamp_nonneg M (u r 1)))
    have h0le := hg_mono ⟨le_rfl, hT⟩ ht ht.1
    simp only [hu0_eq, mul_zero, add_zero, sub_self] at h0le
    have hs_pos := IsPhysiologicalRates.s_pos (P := P)
    calc u t 0 + u t 1 ≤ u₀ 0 + u₀ 1 + P.s * t := by linarith
      _ ≤ |u₀ 0| + |u₀ 1| + |P.s| * T := by
          refine add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) ?_
          rw [abs_of_pos hs_pos]; exact mul_le_mul_of_nonneg_left ht.2 hs_pos.le
  intro t ht
  refine ⟨hu01_le t ht, ?_⟩
  let M₁₂ := |u₀ 0| + |u₀ 1| + |P.s| * T
  have hg_mono : MonotoneOn (fun r ↦ (u₀ 2 + P.ρ * M₁₂ * r) - u r 2) (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (((continuous_const.add (continuous_const.mul continuous_id)).sub
        ((continuous_coord 2).comp hu_cont)).continuousOn)
      (f' := fun r ↦ P.ρ * (M₁₂ - clamp M (u r 1)) +
        P.β₂ * clamp M (u r 0) * clamp M (u r 2) + P.c * clamp M (u r 2))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      have hd_lin : HasDerivAt (fun s ↦ u₀ 2 + P.ρ * M₁₂ * s) (P.ρ * M₁₂) r := by
        simpa using ((hasDerivAt_id r).const_mul (P.ρ * M₁₂)).const_add (u₀ 2)
      refine (hd_lin.sub (hu_coord 2 r hr)).hasDerivWithinAt.congr_deriv ?_
      simp only [clampStateVec, hivVectorField_two, mkStateVec_zero, mkStateVec_one,
        mkStateVec_two]; ring
    · rw [interior_Icc] at hr
      have hrIcc := Set.Ioo_subset_Icc_self hr
      have hc1_le : clamp M (u r 1) ≤ M₁₂ := by
        calc clamp M (u r 1) ≤ u r 1 := by
              rw [clamp, max_eq_right (le_min hM_pos.le (hu_nn r hrIcc).2.1)]
              exact min_le_right M (u r 1)
          _ ≤ u r 0 + u r 1 := le_add_of_nonneg_left (hu_nn r hrIcc).1
          _ ≤ M₁₂ := hu01_le r hrIcc
      exact add_nonneg
        (add_nonneg (mul_nonneg (IsPhysiologicalRates.ρ_pos (P := P)).le (sub_nonneg.2 hc1_le))
          (mul_nonneg (mul_nonneg (IsPhysiologicalRates.β₂_pos (P := P)).le
            (clamp_nonneg M (u r 0))) (clamp_nonneg M (u r 2))))
        (mul_nonneg (IsPhysiologicalRates.c_pos (P := P)).le (clamp_nonneg M (u r 2)))
  have h0le := hg_mono ⟨le_rfl, hT⟩ ht ht.1
  simp only [hu0_eq, mul_zero, add_zero, sub_self] at h0le
  have hρ := IsPhysiologicalRates.ρ_pos (P := P)
  have hM12_nn : 0 ≤ M₁₂ := by positivity
  calc u t 2 ≤ u₀ 2 + P.ρ * M₁₂ * t := by linarith
    _ ≤ |u₀ 2| + |P.ρ| * M₁₂ * T := by
        refine add_le_add (le_abs_self _) ?_
        rw [abs_of_pos hρ]; exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hρ.le hM12_nn)

/-- Global existence of a forward solution in the invariant nonnegative box $[0, M]^3$. -/
private lemma exists_forwardSolution_in_box (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) :
    ∃ u : ℝ → StateVec, IsForwardSolution P d E u₀ T u ∧
      ∀ t ∈ Set.Icc 0 T,
        0 ≤ u t 0 ∧ 0 ≤ u t 1 ∧ 0 ≤ u t 2 ∧
        u t 0 + u t 1 ≤ |u₀ 0| + |u₀ 1| + |P.s| * T ∧
        u t 2 ≤ |u₀ 2| + |P.ρ| * (|u₀ 0| + |u₀ 1| + |P.s| * T) * T := by
  have hM_pos : 0 < hivStateBound P u₀ T := hivStateBound_pos P u₀ hT
  obtain ⟨dMax, hdMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.1
  obtain ⟨eMax, heMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  have hclamp_cont := continuousOn_hivVectorField_clamp P (hivStateBound P u₀ T) hd.1 hE_cont
  have hL_pos := hivLocalLipConst_pos P dMax eMax (2 * hivStateBound P u₀ T)
  have hclamp_lip : ∀ t ∈ Set.Icc 0 T, ∀ u v : StateVec,
      ‖hivVectorField P d E t (clampStateVec (hivStateBound P u₀ T) u) -
          hivVectorField P d E t (clampStateVec (hivStateBound P u₀ T) v)‖ ≤
        hivLocalLipConst P dMax eMax (2 * hivStateBound P u₀ T) * ‖u - v‖ := by
    intro t ht u v
    have hdt : |d t| ≤ dMax := by simpa [Real.norm_eq_abs] using hdMax t ht
    have hEt : |E t| ≤ eMax := by simpa [Real.norm_eq_abs] using heMax t ht
    exact (norm_hivVectorField_sub_le P hdt hEt
      (norm_clampStateVec_le hM_pos.le u) (norm_clampStateVec_le hM_pos.le v)).trans
      (mul_le_mul_of_nonneg_left (norm_clampStateVec_sub_le (hivStateBound P u₀ T) u v) hL_pos.le)
  obtain ⟨u, hu_cont, hu0_eq, hu_deriv⟩ :=
    exists_global_ode_on_Icc (v := fun t x ↦
      hivVectorField P d E t (clampStateVec (hivStateBound P u₀ T) x))
      hT hclamp_cont hL_pos hclamp_lip u₀
  have hu_coord : ∀ (i : Fin 3) (r : ℝ), r ∈ Set.Ioo 0 T →
      HasDerivAt (fun s ↦ u s i)
        (hivVectorField P d E r (clampStateVec (hivStateBound P u₀ T) (u r)) i) r :=
    fun i r hr ↦ hasDerivAt_coord_of
      ((hu_deriv r (Set.Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)) i
  have hu_nn := clamped_solution_nonneg P (hivStateBound P u₀ T) T d E hu₀ hu_cont hu0_eq hu_coord
  have hu_up := clamped_solution_upper P (hivStateBound P u₀ T) T hT hM_pos hd hE_nn hu_cont
    hu0_eq hu_nn hu_coord
  refine ⟨u, ⟨hu0_eq, fun t ht ↦ ?_⟩, fun t ht ↦
    ⟨(hu_nn t ht).1, (hu_nn t ht).2.1, (hu_nn t ht).2.2, (hu_up t ht).1, (hu_up t ht).2⟩⟩
  have hnn := hu_nn t ht
  have hup := hu_up t ht
  have hM12_nn : 0 ≤ |u₀ 0| + |u₀ 1| + |P.s| * T := by positivity
  have hM3_nn : 0 ≤ |u₀ 2| + |P.ρ| * (|u₀ 0| + |u₀ 1| + |P.s| * T) * T := by positivity
  have hM12_le : |u₀ 0| + |u₀ 1| + |P.s| * T ≤ hivStateBound P u₀ T :=
    (le_add_of_nonneg_right hM3_nn).trans (le_add_of_nonneg_right zero_le_one)
  have hM3_le : |u₀ 2| + |P.ρ| * (|u₀ 0| + |u₀ 1| + |P.s| * T) * T ≤ hivStateBound P u₀ T :=
    (le_add_of_nonneg_left hM12_nn).trans (le_add_of_nonneg_right zero_le_one)
  have hc0 : clamp (hivStateBound P u₀ T) (u t 0) = u t 0 :=
    clamp_eq_self hnn.1 ((le_add_of_nonneg_right hnn.2.1).trans (hup.1.trans hM12_le))
  have hc1 : clamp (hivStateBound P u₀ T) (u t 1) = u t 1 :=
    clamp_eq_self hnn.2.1 ((le_add_of_nonneg_left hnn.1).trans (hup.1.trans hM12_le))
  have hc2 : clamp (hivStateBound P u₀ T) (u t 2) = u t 2 :=
    clamp_eq_self hnn.2.2 (hup.2.trans hM3_le)
  have hunclamp : hivVectorField P d E t (clampStateVec (hivStateBound P u₀ T) (u t)) =
      hivVectorField P d E t (u t) :=
    congrArg (hivVectorField P d E t) (by rw [clampStateVec, hc0, hc1, hc2, mkStateVec_eta])
  rw [← hunclamp]
  exact hu_deriv t ht

/-- Any two forward solutions on $[0, T]$ with the same initial state $u_0$ agree everywhere on
$[0, T]$. -/
theorem eq_on_of_isForwardSolution {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec} {T : ℝ}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    {u v : ℝ → StateVec} (hu : IsForwardSolution P d E u₀ T u)
    (hv : IsForwardSolution P d E u₀ T v) :
    ∀ t ∈ Set.Icc 0 T, u t = v t := by
  intro t ht
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨dMax, hdMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨eMax, heMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  let R := max (max Ru Rv) 0
  let K : ℝ≥0 := Real.toNNReal (hivLocalLipConst P dMax eMax R)
  have hu_right : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt u (hivVectorField P d E s (u s)) (Set.Ici s) s := fun s hs ↦
    (hu.2 s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hs.2, fun r hr ↦ ⟨hs.1.trans hr.2, hr.1.le⟩⟩)
  have hv_right : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt v (hivVectorField P d E s (v s)) (Set.Ici s) s := fun s hs ↦
    (hv.2 s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hs.2, fun r hr ↦ ⟨hs.1.trans hr.2, hr.1.le⟩⟩)
  have hlip : ∀ s ∈ Set.Ico 0 T,
      LipschitzOnWith K (hivVectorField P d E s) { z : StateVec | ‖z‖ ≤ R } := fun s hs ↦
    lipschitzOnWith_hivVectorField P
      (by simpa [Real.norm_eq_abs] using hdMax s (Set.Ico_subset_Icc_self hs))
      (by simpa [Real.norm_eq_abs] using heMax s (Set.Ico_subset_Icc_self hs))
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := hivVectorField P d E)
    (s := fun _ ↦ { z : StateVec | ‖z‖ ≤ R }) (K := K) (a := 0) (b := T) (δ := 0)
    hlip hu.continuousOn hu_right
    (fun s hs ↦ (hRu s (Set.Ico_subset_Icc_self hs)).trans
      ((le_max_left Ru Rv).trans (le_max_left _ 0)))
    hv.continuousOn hv_right
    (fun s hs ↦ (hRv s (Set.Ico_subset_Icc_self hs)).trans
      ((le_max_right Ru Rv).trans (le_max_left _ 0)))
    (by simp [hu.1, hv.1]) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.1 hdist

/-- Unique global trajectory $u(t) = (u_1(t), u_2(t), u_3(t))^\top$ of the acute HIV forward
model on $[0, T]$. -/
noncomputable def forwardTrajectory (P : HIVRates) (d E : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    ℝ → StateVec :=
  dite (∃ u, IsForwardSolution P d E u₀ T u) (h := Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ u₀)

/-- Initial value `forwardTrajectory P d E u₀ T 0 = u₀`. -/
@[simp]
theorem forwardTrajectory_zero (P : HIVRates) (d E : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    forwardTrajectory P d E u₀ T 0 = u₀ := by
  unfold forwardTrajectory; split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl

/-- Continuity of `forwardTrajectory` on $[0, T]$. -/
theorem continuousOn_forwardTrajectory (P : HIVRates) (d E : ℝ → ℝ) (u₀ : StateVec) (T : ℝ) :
    ContinuousOn (forwardTrajectory P d E u₀ T) (Set.Icc 0 T) := by
  unfold forwardTrajectory; split_ifs with h
  · exact (Classical.choose_spec h).continuousOn
  · exact continuousOn_const

/-- Under physiological rate positivity, admissible death rate $d$, nonnegative continuous control
$E$ on $[0, T]$ ($T \ge 0$), and admissible initial state $u_0$, `forwardTrajectory` solves the
forward acute HIV initial value problem on $[0, T]$. -/
theorem isForwardSolution_forwardTrajectory (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) :
    IsForwardSolution P d E u₀ T (forwardTrajectory P d E u₀ T) := by
  obtain ⟨u, hu, _⟩ := exists_forwardSolution_in_box P hT hd hE_cont hE_nn hu₀
  unfold forwardTrajectory; split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd ⟨u, hu⟩ h

/-- Uniqueness of the forward solution on $[0, T]$: any solution $u$ of `IsForwardSolution` agrees
with `forwardTrajectory` on $[0, T]$. -/
theorem eq_forwardTrajectory_of_isForwardSolution {P : HIVRates} {d E : ℝ → ℝ} {u₀ : StateVec}
    {T : ℝ} (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    {u : ℝ → StateVec} (hu : IsForwardSolution P d E u₀ T u) :
    ∀ t ∈ Set.Icc 0 T, u t = forwardTrajectory P d E u₀ T t := by
  have htraj : IsForwardSolution P d E u₀ T (forwardTrajectory P d E u₀ T) := by
    unfold forwardTrajectory; split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd ⟨u, hu⟩ h
  exact eq_on_of_isForwardSolution hd hE hu htraj

/-- Existence and uniqueness on $[0, T]$ of the forward HIV trajectory up to equality on
$[0, T]$. -/
theorem existsUnique_forwardSolution_on_Icc (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) :
    IsForwardSolution P d E u₀ T (forwardTrajectory P d E u₀ T) ∧
      ∀ v : ℝ → StateVec, IsForwardSolution P d E u₀ T v →
        EqOn v (forwardTrajectory P d E u₀ T) (Set.Icc 0 T) :=
  ⟨isForwardSolution_forwardTrajectory P hT hd hE_cont hE_nn hu₀,
   fun _ hv _ ht ↦ eq_forwardTrajectory_of_isForwardSolution hd.1 hE_cont hv _ ht⟩

private lemma forwardTrajectory_box_estimates (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ forwardTrajectory P d E u₀ T t 0 ∧
      0 ≤ forwardTrajectory P d E u₀ T t 1 ∧
      0 ≤ forwardTrajectory P d E u₀ T t 2 ∧
      forwardTrajectory P d E u₀ T t 0 + forwardTrajectory P d E u₀ T t 1 ≤
        |u₀ 0| + |u₀ 1| + |P.s| * T ∧
      forwardTrajectory P d E u₀ T t 2 ≤
        |u₀ 2| + |P.ρ| * (|u₀ 0| + |u₀ 1| + |P.s| * T) * T := by
  obtain ⟨u, hu, hbox⟩ := exists_forwardSolution_in_box P hT hd hE_cont hE_nn hu₀
  have heq := eq_forwardTrajectory_of_isForwardSolution hd.1 hE_cont hu t ht
  simpa [heq] using hbox t ht

/-- Nonnegativity of all three state coordinates of `forwardTrajectory` on $[0, T]$. -/
theorem forwardTrajectory_coord_nonneg (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T)
    {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d) (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ forwardTrajectory P d E u₀ T t i := by
  obtain ⟨h0, h1, h2, _, _⟩ := forwardTrajectory_box_estimates P hT hd hE_cont hE_nn hu₀ ht
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Nonnegativity of the infected CD4+ T-cell count $u_2(t)$ (`u t 1`) on $[0, T]$. -/
theorem forwardTrajectory_one_nonneg (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T)
    {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d) (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ forwardTrajectory P d E u₀ T t 1 :=
  forwardTrajectory_coord_nonneg P hT hd hE_cont hE_nn hu₀ 1 ht

/-- Uniform Euclidean norm upper bound $\|u(t)\| \le \mathrm{hivStateBound}(P, u_0, T)$ on $[0, T]$
for any nonnegative continuous control $E$. -/
theorem norm_forwardTrajectory_le_of_nonneg (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardTrajectory P d E u₀ T t‖ ≤ hivStateBound P u₀ T := by
  obtain ⟨h0, h1, h2, h01, h2b⟩ := forwardTrajectory_box_estimates P hT hd hE_cont hE_nn hu₀ ht
  calc ‖forwardTrajectory P d E u₀ T t‖
      ≤ |forwardTrajectory P d E u₀ T t 0| + |forwardTrajectory P d E u₀ T t 1| +
          |forwardTrajectory P d E u₀ T t 2| := norm_le_sum_abs _
    _ = (forwardTrajectory P d E u₀ T t 0 + forwardTrajectory P d E u₀ T t 1) +
          forwardTrajectory P d E u₀ T t 2 := by
        rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ hivStateBound P u₀ T := by rw [hivStateBound_def]; linarith

/-- Uniform Euclidean norm upper bound $\|u(t)\| \le \mathrm{hivStateBound}(P, u_0, T)$ across all
admissible controls $E \in M_E$ and all $t \in [0, T]$. -/
theorem norm_forwardTrajectory_le (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T)
    {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d) (hE : E ∈ admissibleControlSet T)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖forwardTrajectory P d E u₀ T t‖ ≤ hivStateBound P u₀ T :=
  norm_forwardTrajectory_le_of_nonneg P hT hd hE.1
    (fun _ hs ↦ (pos_of_mem_admissibleControlSet hE hs).le) hu₀ ht

private lemma forwardTrajectory_coord_exp_lower {P : HIVRates} {T K : ℝ} (hK : 0 ≤ K)
    {d E : ℝ → ℝ} {u₀ : StateVec} (i : Fin 3) (hu₀_i : 0 ≤ u₀ i)
    (hsol : IsForwardSolution P d E u₀ T (forwardTrajectory P d E u₀ T))
    (hdiff : ∀ r ∈ Set.Icc 0 T,
      0 ≤ hivVectorField P d E r (forwardTrajectory P d E u₀ T r) i +
        K * forwardTrajectory P d E u₀ T r i)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u₀ i * Real.exp (-K * T) ≤ forwardTrajectory P d E u₀ T t i := by
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    (f := fun r ↦ forwardTrajectory P d E u₀ T r i)
    (f' := fun r ↦ hivVectorField P d E r (forwardTrajectory P d E u₀ T r) i)
    (q := fun _ ↦ K)
    (((continuous_coord i).comp_continuousOn hsol.continuousOn).mono
      (Set.Icc_subset_Icc_right ht.2))
    continuousOn_const intervalIntegrable_const
    (fun r hr ↦ hsol.hasDerivAt_coord i ⟨hr.1, hr.2.trans_le ht.2⟩)
    (fun r hr ↦ hdiff r ⟨hr.1.le, hr.2.le.trans ht.2⟩)
  rw [forwardTrajectory_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcmp
  have hexp : Real.exp (-(K * T)) ≤ Real.exp (-(t * K)) := Real.exp_le_exp.2 (by nlinarith [ht.2])
  calc u₀ i * Real.exp (-K * T) = u₀ i * Real.exp (-(K * T)) := by congr 2; ring
    _ ≤ u₀ i * Real.exp (-(t * K)) := mul_le_mul_of_nonneg_left hexp hu₀_i
    _ ≤ forwardTrajectory P d E u₀ T t i := hcmp

/-- Explicit control-independent exponential lower bound on uninfected CD4+ T-cells $u_1(t)$
(`u t 0`) on $[0, T]$. -/
theorem forwardTrajectory_zero_lower_bound (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u₀ 0 * Real.exp (-(P.β₁ * hivStateBound P u₀ T + P.μ) * T) ≤
      forwardTrajectory P d E u₀ T t 0 := by
  have hK_nn : 0 ≤ P.β₁ * hivStateBound P u₀ T + P.μ :=
    add_nonneg (mul_nonneg (IsPhysiologicalRates.β₁_pos (P := P)).le
      (hivStateBound_pos P u₀ hT).le) (IsPhysiologicalRates.μ_pos (P := P)).le
  refine forwardTrajectory_coord_exp_lower hK_nn 0 hu₀.1.le
    (isForwardSolution_forwardTrajectory P hT hd hE_cont hE_nn hu₀) (fun r hr ↦ ?_) ht
  have hu0 := forwardTrajectory_coord_nonneg P hT hd hE_cont hE_nn hu₀ 0 hr
  have hu2_le : forwardTrajectory P d E u₀ T r 2 ≤ hivStateBound P u₀ T :=
    (le_abs_self _).trans ((coord_le_norm _ 2).trans
      (norm_forwardTrajectory_le_of_nonneg P hT hd hE_cont hE_nn hu₀ hr))
  have hprod : 0 ≤ P.β₁ * forwardTrajectory P d E u₀ T r 0 *
      (hivStateBound P u₀ T - forwardTrajectory P d E u₀ T r 2) :=
    mul_nonneg (mul_nonneg (IsPhysiologicalRates.β₁_pos (P := P)).le hu0) (sub_nonneg.2 hu2_le)
  simp only [hivVectorField_zero]
  linarith [IsPhysiologicalRates.s_pos (P := P)]

/-- Strict positivity $0 < u_1(t)$ (`u t 0`) of uninfected CD4+ T-cells on $[0, T]$. -/
theorem forwardTrajectory_zero_pos (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T)
    {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d) (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 < forwardTrajectory P d E u₀ T t 0 :=
  lt_of_lt_of_le (mul_pos hu₀.1 (Real.exp_pos _))
    (forwardTrajectory_zero_lower_bound P hT hd hE_cont hE_nn hu₀ ht)

/-- Explicit control-independent exponential lower bound on the viral load $u_3(t)$ (`u t 2`) on
$[0, T]$. -/
theorem forwardTrajectory_two_lower_bound (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u₀ 2 * Real.exp (-(P.β₂ * hivStateBound P u₀ T + P.c) * T) ≤
      forwardTrajectory P d E u₀ T t 2 := by
  have hK_nn : 0 ≤ P.β₂ * hivStateBound P u₀ T + P.c :=
    add_nonneg (mul_nonneg (IsPhysiologicalRates.β₂_pos (P := P)).le
      (hivStateBound_pos P u₀ hT).le) (IsPhysiologicalRates.c_pos (P := P)).le
  refine forwardTrajectory_coord_exp_lower hK_nn 2 hu₀.2.2.le
    (isForwardSolution_forwardTrajectory P hT hd hE_cont hE_nn hu₀) (fun r hr ↦ ?_) ht
  have hu1 := forwardTrajectory_coord_nonneg P hT hd hE_cont hE_nn hu₀ 1 hr
  have hu2 := forwardTrajectory_coord_nonneg P hT hd hE_cont hE_nn hu₀ 2 hr
  have hu0_le : forwardTrajectory P d E u₀ T r 0 ≤ hivStateBound P u₀ T :=
    (le_abs_self _).trans ((coord_le_norm _ 0).trans
      (norm_forwardTrajectory_le_of_nonneg P hT hd hE_cont hE_nn hu₀ hr))
  have hprod1 : 0 ≤ P.ρ * forwardTrajectory P d E u₀ T r 1 :=
    mul_nonneg (IsPhysiologicalRates.ρ_pos (P := P)).le hu1
  have hprod2 : 0 ≤ P.β₂ * forwardTrajectory P d E u₀ T r 2 *
      (hivStateBound P u₀ T - forwardTrajectory P d E u₀ T r 0) :=
    mul_nonneg (mul_nonneg (IsPhysiologicalRates.β₂_pos (P := P)).le hu2) (sub_nonneg.2 hu0_le)
  simp only [hivVectorField_two]
  linarith

/-- Strict positivity $0 < u_3(t)$ (`u t 2`) of free virions on $[0, T]$. -/
theorem forwardTrajectory_two_pos (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} (hT : 0 ≤ T)
    {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d) (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 < forwardTrajectory P d E u₀ T t 2 :=
  lt_of_lt_of_le (mul_pos hu₀.2.2 (Real.exp_pos _))
    (forwardTrajectory_two_lower_bound P hT hd hE_cont hE_nn hu₀ ht)

/-- Strict positivity $0 < u_2(t)$ (`u t 1`) of infected CD4+ T-cells for all strictly positive
times $t \in (0, T]$, even when $u_2(0) = 0$. -/
theorem forwardTrajectory_one_pos (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d) (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    0 < forwardTrajectory P d E u₀ T t 1 := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2
  have hsol := isForwardSolution_forwardTrajectory P hT hd hE_cont hE_nn hu₀
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.1.mul hE_cont)
  let K := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right K₀ 0
  let low₀ := u₀ 0 * Real.exp (-(P.β₁ * hivStateBound P u₀ T + P.μ) * T)
  let low₂ := u₀ 2 * Real.exp (-(P.β₂ * hivStateBound P u₀ T + P.c) * T)
  let c₀ := P.β₁ * low₀ * low₂
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos (IsPhysiologicalRates.β₁_pos (P := P))
      (mul_pos hu₀.1 (Real.exp_pos _))) (mul_pos hu₀.2.2 (Real.exp_pos _))
  let g : ℝ → ℝ := fun r ↦ forwardTrajectory P d E u₀ T r 1 * Real.exp (K * r) - c₀ * r
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      ((((((continuous_coord 1).comp_continuousOn hsol.continuousOn).mono
        (Set.Icc_subset_Icc_right ht.2)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub
        (continuous_const.mul continuous_id).continuousOn))
      (f' := fun r ↦ (P.β₁ * forwardTrajectory P d E u₀ T r 0 *
          forwardTrajectory P d E u₀ T r 2 +
        (K - d r * E r) * forwardTrajectory P d E u₀ T r 1) * Real.exp (K * r) - c₀)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      have hd1 := hsol.hasDerivAt_coord 1 ⟨hr.1, hr.2.trans_le ht.2⟩
      have hde : HasDerivAt (fun s ↦ Real.exp (K * s)) (K * Real.exp (K * r)) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).const_mul K).exp
      have hdc : HasDerivAt (fun s ↦ c₀ * s) c₀ r := by
        simpa using (hasDerivAt_id r).const_mul c₀
      refine ((hd1.mul hde).sub hdc).hasDerivWithinAt.congr_deriv ?_
      simp only [hivVectorField_one]; ring
    · rw [interior_Icc] at hr
      have hrIcc : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
      have hu0_ge := forwardTrajectory_zero_lower_bound P hT hd hE_cont hE_nn hu₀ hrIcc
      have hu2_ge := forwardTrajectory_two_lower_bound P hT hd hE_cont hE_nn hu₀ hrIcc
      have hu1_nn := forwardTrajectory_one_nonneg P hT hd hE_cont hE_nn hu₀ hrIcc
      have hdE_abs : |d r * E r| ≤ K₀ := by simpa [Real.norm_eq_abs] using hK₀ r hrIcc
      have hdE_le : d r * E r ≤ K := (le_abs_self _).trans (hdE_abs.trans (le_max_left K₀ 0))
      have hβ₁ := IsPhysiologicalRates.β₁_pos (P := P)
      have hl0_nn : 0 ≤ low₀ := mul_nonneg hu₀.1.le (Real.exp_pos _).le
      have hc0_le : c₀ ≤ P.β₁ * forwardTrajectory P d E u₀ T r 0 *
          forwardTrajectory P d E u₀ T r 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu0_ge hβ₁.le) hu2_ge
          (mul_nonneg hu₀.2.2.le (Real.exp_pos _).le)
          (mul_nonneg hβ₁.le (hl0_nn.trans hu0_ge))
      have hexp_ge : 1 ≤ Real.exp (K * r) := Real.one_le_exp (mul_nonneg hK_nn hr.1.le)
      have hterm2_nn : 0 ≤ (K - d r * E r) * forwardTrajectory P d E u₀ T r 1 :=
        mul_nonneg (sub_nonneg.2 hdE_le) hu1_nn
      nlinarith
  have h0le := hg_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
  have hg0 : 0 ≤ g 0 := by
    simp only [g, forwardTrajectory_zero, mul_zero, Real.exp_zero, mul_one, sub_zero]
    exact hu₀.2.1
  have hprod_pos : 0 < forwardTrajectory P d E u₀ T t 1 * Real.exp (K * t) :=
    lt_of_lt_of_le (mul_pos hc₀_pos ht.1) (by dsimp only [g] at h0le; linarith)
  exact (mul_pos_iff_of_pos_right (Real.exp_pos (K * t))).1 hprod_pos

/-- Control-independent positive lower bound on total CD4+ T-cells $u_1(t) + u_2(t)$ on $[0, T]$. -/
theorem forwardTrajectory_tcell_sum_lower_bound (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u₀ 0 * Real.exp (-(P.β₁ * hivStateBound P u₀ T + P.μ) * T) ≤
      forwardTrajectory P d E u₀ T t 0 + forwardTrajectory P d E u₀ T t 1 :=
  (forwardTrajectory_zero_lower_bound P hT hd hE_cont hE_nn hu₀ ht).trans
    (le_add_of_nonneg_right (forwardTrajectory_one_nonneg P hT hd hE_cont hE_nn hu₀ ht))

/-- Strict positivity $0 < u_1(t) + u_2(t)$ of total CD4+ T-cells on $[0, T]$. -/
theorem forwardTrajectory_tcell_sum_pos (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ}
    (hT : 0 ≤ T) {d E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 < forwardTrajectory P d E u₀ T t 0 + forwardTrajectory P d E u₀ T t 1 :=
  add_pos_of_pos_of_nonneg
    (forwardTrajectory_zero_pos P hT hd hE_cont hE_nn hu₀ ht)
    (forwardTrajectory_one_nonneg P hT hd hE_cont hE_nn hu₀ ht)

end Papers.arxiv_2508_13123
