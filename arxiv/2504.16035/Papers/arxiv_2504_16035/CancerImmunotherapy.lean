module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Zhang, Wandi Ding, Huaiping Zhu,
   "Universal differential equations for optimal control problems and its application on cancer
   therapy", arXiv:2504.16035, https://arxiv.org/abs/2504.16035. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2504_16035.UdeOptimalControl

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cancer Immunotherapy and Chemo-Immunotherapy Optimal Control Model

Formalization of Section 4 and Tables 1–2 of Wenjing Zhang, Wandi Ding,
and Huaiping Zhu, *Universal differential equations for optimal control problems and its
application on cancer therapy* (`arXiv:2504.16035`):

- Five-compartment tumor–immune dynamical system (`\eqref{eqn1}`, lines 408–421) on `Fin 5 → ℝ`
  with capped logistic cancer growth rate `F(C) = min {r_{max}, r_C (1 - C / C*)}`, baseline
  parameter estimates (`Table 1`, lines 636–650), and initial conditions (`Table 2`,
  lines 661–665).
- Admissible control box `U = [m_1, M_1] × [m_2, M_2]` (`\eqref{eqn46}`, `\eqref{eqn52}`), drug
  dosage functions `v_1 = u_1 - m_1` and `v_2 = M_2 - u_2` (`\eqref{eqn47}`), therapeutic and
  quadratic toxicity costs (`\eqref{eqn48}`–`\eqref{eqn50}`), and Bolza objective functional `J_1`
  (`\eqref{eqn51}`).
- Gaussian Error Linear Unit (`GELU`) activation defined via the standard normal cumulative
  distribution function, its exact derivative `Φ(x) + x φ(x)`, the `[2, 10, 10, 2]` neural network
  control parameterization with sliding box transformation (`\eqref{eqn53}`), strict box-constraint
  feasibility for all parameters, and a counterexample to the `M_1, m_1` typo in `\eqref{eqn53}`
  line 525.
- Three-control chemo-immunotherapy extension (`\eqref{eqn54}`–`\eqref{eqn56}`) with immunogenic
  cell death (ICD) multipliers `u_A(u_3) = 1 + e_1 tanh(-ln u_3)` and
  `u_I(u_3) = 1 + e_2 tanh(-ln u_3)` and strict boost bounds for `0 < u_3 < 1`.
- Total T-cell conservation/relaxation law (`d(E + S)/dt = -r_E (E - E*) - r_S (S - S*)`),
  closed-form exponential relaxation when `r_E = r_S`, invariance of the tumor-free subspace
  `C = A = I = 0`, and exact equilibrium `(0, 0, 0, E*, S*)` under complete co-suppression
  blockade (`u_2 = 0`).

## Main declarations

- `Papers.arxiv_2504_16035.cancer`, `Papers.arxiv_2504_16035.antigen`,
  `Papers.arxiv_2504_16035.inflammation`, `Papers.arxiv_2504_16035.effector`,
  `Papers.arxiv_2504_16035.nonEffector`, `Papers.arxiv_2504_16035.mkCancerState`:
  canonical `Fin 5 → ℝ` state accessors and constructor (`\eqref{eqn1}`).
- `Papers.arxiv_2504_16035.ImmunotherapyParams`, `Papers.arxiv_2504_16035.baselineParams`,
  `Papers.arxiv_2504_16035.baselineInitialState`, `Papers.arxiv_2504_16035.cancerGrowthRate`,
  `Papers.arxiv_2504_16035.immunotherapyField`: biological parameters, Tables 1–2 values, and
  5-compartment ODE vector field (`\eqref{eqn1}`).
- `Papers.arxiv_2504_16035.strictControlBox`, `Papers.arxiv_2504_16035.admissibleControlBox`,
  `Papers.arxiv_2504_16035.costimDose`, `Papers.arxiv_2504_16035.cosuppDose`,
  `Papers.arxiv_2504_16035.terminalPayoff`,
  `Papers.arxiv_2504_16035.therapeuticRunningCost`,
  `Papers.arxiv_2504_16035.toxicityRunningCost`,
  `Papers.arxiv_2504_16035.immunotherapyObjective`:
  optimal control constraints and cost functionals (`\eqref{eqn46}`–`\eqref{eqn52}`).
- `Papers.arxiv_2504_16035.gelu`, `Papers.arxiv_2504_16035.hasDerivAt_gelu`,
  `Papers.arxiv_2504_16035.slideUp`, `Papers.arxiv_2504_16035.slideDown`,
  `Papers.arxiv_2504_16035.nnImmunotherapyControl`,
  `Papers.arxiv_2504_16035.nnImmunotherapyControl_mem_strictBox`,
  `Papers.arxiv_2504_16035.counterexample_slideDown_typo`: GELU–tanh network control and
  sliding-window feasibility (`\eqref{eqn53}`).
- `Papers.arxiv_2504_16035.icdAntigenBoost`, `Papers.arxiv_2504_16035.icdInflammationBoost`,
  `Papers.arxiv_2504_16035.chemoImmunoField`, `Papers.arxiv_2504_16035.chemoImmunoObjective`,
  `Papers.arxiv_2504_16035.icdAntigenBoost_mem_Ioo_of_lt_one`,
  `Papers.arxiv_2504_16035.icdInflammationBoost_mem_Ioo_of_lt_one`: chemo-immunotherapy model
  and ICD boost bounds (`\eqref{eqn54}`–`\eqref{eqn56}`).
- `Papers.arxiv_2504_16035.total_tcell_deriv_eq`,
  `Papers.arxiv_2504_16035.total_tcell_closed_form_of_equal_rates`,
  `Papers.arxiv_2504_16035.tumorFreeSubspace_invariant`,
  `Papers.arxiv_2504_16035.tumorFreeEquilibrium_is_equilibrium_of_cosupp_zero`: dynamical
  invariants and equilibria of `\eqref{eqn1}` and `\eqref{eqn54}`.

## Source correspondence

- `A_OP_Mar2025.tex`:
  - `\label{Application}`, `\eqref{eqn1}`, `Table 1`, `Table 2`: `mkCancerState`,
    `ImmunotherapyParams`, `baselineParams`, `baselineInitialState`, `cancerGrowthRate`,
    `immunotherapyField`.
  - `\eqref{eqn46}`–`\eqref{eqn52}`: `strictControlBox`, `admissibleControlBox`, `costimDose`,
    `cosuppDose`, `terminalPayoff`, `therapeuticRunningCost`, `toxicityRunningCost`,
    `immunotherapyObjective`.
  - `\eqref{eqn53}`: `gelu`, `hasDerivAt_gelu`, `slideUp`, `slideDown`,
    `nnImmunotherapyControl`, `nnImmunotherapyControl_mem_strictBox`.
  - `\eqref{eqn54}`–`\eqref{eqn56}`: `icdAntigenBoost`, `icdInflammationBoost`,
    `chemoImmunoField`, `chemoImmunoObjective`, `icdAntigenBoost_mem_Ioo_of_lt_one`,
    `icdInflammationBoost_mem_Ioo_of_lt_one`.

## Formalization notes

- In Eq. (34) (Section 4.2), the sliding transformation for `u_2(t)` is printed using `M_1`
  and `m_1` (`M_1 + \frac{M_1 - m_1}{2}(NN_p[2, t] - 1)`) rather than `M_2` and `m_2` as in
  Eq. (36) (Section 4.5); see `counterexample_slideDown_typo`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16035

open MeasureTheory Set NeuralNetwork

/-! ### Five-compartment cancer-immune state and model parameters (`\eqref{eqn1}`, Tables 1–2) -/

section CancerImmuneModel

/-- Cancer cell concentration `C` (`Fin 5 → ℝ` coordinate `0`). -/
def cancer (x : Fin 5 → ℝ) : ℝ := x 0

/-- Tumor-specific antigen concentration `A` (`Fin 5 → ℝ` coordinate `1`). -/
def antigen (x : Fin 5 → ℝ) : ℝ := x 1

/-- Inflammatory signal concentration `I` (`Fin 5 → ℝ` coordinate `2`). -/
def inflammation (x : Fin 5 → ℝ) : ℝ := x 2

/-- Effector T-cell concentration `E` (`Fin 5 → ℝ` coordinate `3`). -/
def effector (x : Fin 5 → ℝ) : ℝ := x 3

/-- Non-effector (tolerogenic) T-cell concentration `S` (`Fin 5 → ℝ` coordinate `4`). -/
def nonEffector (x : Fin 5 → ℝ) : ℝ := x 4

/-- Construct a 5-compartment state vector `(C, A, I, E, S) ∈ Fin 5 → ℝ`. -/
def mkCancerState (C A I E S : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => C
  | ⟨1, _⟩ => A
  | ⟨2, _⟩ => I
  | ⟨3, _⟩ => E
  | ⟨4, _⟩ => S

@[simp, grind =] lemma cancer_mkCancerState (C A I E S : ℝ) :
    cancer (mkCancerState C A I E S) = C := rfl

@[simp, grind =] lemma antigen_mkCancerState (C A I E S : ℝ) :
    antigen (mkCancerState C A I E S) = A := rfl

@[simp, grind =] lemma inflammation_mkCancerState (C A I E S : ℝ) :
    inflammation (mkCancerState C A I E S) = I := rfl

@[simp, grind =] lemma effector_mkCancerState (C A I E S : ℝ) :
    effector (mkCancerState C A I E S) = E := rfl

@[simp, grind =] lemma nonEffector_mkCancerState (C A I E S : ℝ) :
    nonEffector (mkCancerState C A I E S) = S := rfl

lemma mkCancerState_eta (x : Fin 5 → ℝ) :
    mkCancerState (cancer x) (antigen x) (inflammation x) (effector x) (nonEffector x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Biological parameters of the cancer–immune ODE model (`Table 1`, lines 636–650). -/
@[ext]
structure ImmunotherapyParams where
  /-- Logistic growth rate of cancer `r_C` (`day⁻¹`). -/
  rC : ℝ
  /-- Maximum growth rate of cancer `r_{max}` (`day⁻¹`). -/
  rMax : ℝ
  /-- Cancer steady-state concentration `C*` (`cells/nL`). -/
  cStar : ℝ
  /-- Killing rate of cancer cells by effector T cells `\kappa` (`nL/(cells·day)`). -/
  kappa : ℝ
  /-- Antigen presentation source rate `r_A` (`pep/(nL·day)`). -/
  rA : ℝ
  /-- Antigen presentation degradation rate `\delta_A` (`day⁻¹`). -/
  deltaA : ℝ
  /-- Inflammation source rate `r_I` (`(ng·nL)/(cells²·day)`). -/
  rI : ℝ
  /-- Inflammation degradation rate `\delta_I` (`day⁻¹`). -/
  deltaI : ℝ
  /-- Effector T-cell relaxation rate `r_E` (`day⁻¹`). -/
  rE : ℝ
  /-- Effector T-cell base steady state `E*` (`cells/nL`). -/
  eStar : ℝ
  /-- Non-effector T-cell relaxation rate `r_S` (`day⁻¹`). -/
  rS : ℝ
  /-- Non-effector T-cell base steady state `S*` (`cells/nL`). -/
  sStar : ℝ
  /-- Effector T-cell recruitment coefficient `\beta` (`nL³/(pep·ng·cells·day)`). -/
  beta : ℝ
  /-- Non-effector T-cell recruitment coefficient `\gamma` (`nL/(cells·day)`). -/
  gamma : ℝ

/-- Strict positivity of all 14 biological parameters in `ImmunotherapyParams`. -/
def ImmunotherapyParams.IsPositive (p : ImmunotherapyParams) : Prop :=
  0 < p.rC ∧ 0 < p.rMax ∧ 0 < p.cStar ∧ 0 < p.kappa ∧
  0 < p.rA ∧ 0 < p.deltaA ∧ 0 < p.rI ∧ 0 < p.deltaI ∧
  0 < p.rE ∧ 0 < p.eStar ∧ 0 < p.rS ∧ 0 < p.sStar ∧
  0 < p.beta ∧ 0 < p.gamma

/-- Baseline parameter estimates from `Table 1` (lines 636–650). -/
noncomputable def baselineParams : ImmunotherapyParams where
  rC := 1.0
  rMax := 0.09
  cStar := 1000
  kappa := 1.2
  rA := 0.5
  deltaA := 0.8
  rI := 0.4
  deltaI := 3.0
  rE := 1.0
  eStar := 5.0
  rS := 1.0
  sStar := 5.0
  beta := 0.009
  gamma := 37.414

/-- Baseline initial state `(C_0, A_0, I_0, E_0, S_0) = (1000, 10, 10, 10, 10)` from `Table 2`
(lines 661–665). -/
noncomputable def baselineInitialState : Fin 5 → ℝ :=
  mkCancerState 1000 10 10 10 10

/-- All baseline parameters in `Table 1` are strictly positive. -/
theorem baselineParams_isPositive : baselineParams.IsPositive := by
  unfold ImmunotherapyParams.IsPositive baselineParams
  norm_num

/-- Capped logistic cancer growth rate `F(C) = min {r_{max}, r_C (1 - C / C*)}` (line 420).
Guarded for `0 < p.cStar`. -/
noncomputable def cancerGrowthRate (p : ImmunotherapyParams) (C : ℝ) : ℝ :=
  min p.rMax (p.rC * (1 - C / p.cStar))

lemma cancerGrowthRate_def (p : ImmunotherapyParams) (C : ℝ) :
    cancerGrowthRate p C = min p.rMax (p.rC * (1 - C / p.cStar)) := rfl

lemma cancerGrowthRate_le_rMax (p : ImmunotherapyParams) (C : ℝ) :
    cancerGrowthRate p C ≤ p.rMax :=
  min_le_left _ _

lemma cancerGrowthRate_le_logistic (p : ImmunotherapyParams) (C : ℝ) :
    cancerGrowthRate p C ≤ p.rC * (1 - C / p.cStar) :=
  min_le_right _ _

/-- Above carrying capacity `C* ≤ C`, the growth rate `F(C)` is nonpositive when `0 ≤ r_C` and
`0 < C*`. -/
theorem cancerGrowthRate_nonpos_of_ge_cStar {p : ImmunotherapyParams}
    (hrC : 0 ≤ p.rC) (hcStar : 0 < p.cStar) {C : ℝ} (hC : p.cStar ≤ C) :
    cancerGrowthRate p C ≤ 0 := by
  refine (cancerGrowthRate_le_logistic p C).trans ?_
  have hdiv : 1 ≤ C / p.cStar := (one_le_div hcStar).mpr hC
  exact mul_nonpos_of_nonneg_of_nonpos hrC (by linarith)

/-- For small tumor burdens `C ≤ C* (1 - r_{max} / r_C)`, `F(C)` saturates at `r_{max}`. -/
theorem cancerGrowthRate_eq_rMax_of_le {p : ImmunotherapyParams}
    (hrC : 0 < p.rC) (hcStar : 0 < p.cStar) {C : ℝ}
    (hC : C ≤ p.cStar * (1 - p.rMax / p.rC)) :
    cancerGrowthRate p C = p.rMax := by
  rw [cancerGrowthRate, min_eq_left_iff]
  have hdiv : C / p.cStar ≤ 1 - p.rMax / p.rC := (div_le_iff₀ hcStar).mpr (by linarith)
  have hmul : p.rMax / p.rC ≤ 1 - C / p.cStar := by linarith
  have hres := (div_le_iff₀ hrC).mp hmul
  linarith

/-- Right-hand side vector field of the 5-compartment combination immunotherapy ODE system
(`\eqref{eqn1}`, lines 409–416). -/
noncomputable def immunotherapyField (p : ImmunotherapyParams) (u : Fin 2 → ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  let C := cancer x
  let A := antigen x
  let I := inflammation x
  let E := effector x
  let S := nonEffector x
  mkCancerState
    (cancerGrowthRate p C * C - p.kappa * C * E)
    (p.rA * C - p.deltaA * A)
    (p.rI * C * E - p.deltaI * I)
    (-p.rE * (E - p.eStar) + u 0 * p.beta * A * I * E * S - u 1 * p.gamma * E * S)
    (-p.rS * (S - p.sStar) - u 0 * p.beta * A * I * E * S + u 1 * p.gamma * E * S)

end CancerImmuneModel

/-! ### Optimal control constraints, dosages, and objective functional
(`\eqref{eqn46}`–`\eqref{eqn52}`) -/

section ImmunotherapyOptimalControl

/-- Strict interior control box `(m_1, M_1) × (m_2, M_2)` (`\eqref{eqn46}`, line 448). -/
def strictControlBox (m₁ M₁ m₂ M₂ : ℝ) : Set (Fin 2 → ℝ) :=
  {u | m₁ < u 0 ∧ u 0 < M₁ ∧ m₂ < u 1 ∧ u 1 < M₂}

/-- Closed admissible control set `U = [m_1, M_1] × [m_2, M_2]` (`\eqref{eqn52}`, line 502). -/
def admissibleControlBox (m₁ M₁ m₂ M₂ : ℝ) : Set (Fin 2 → ℝ) :=
  {u | m₁ ≤ u 0 ∧ u 0 ≤ M₁ ∧ m₂ ≤ u 1 ∧ u 1 ≤ M₂}

lemma strictControlBox_subset_admissibleControlBox (m₁ M₁ m₂ M₂ : ℝ) :
    strictControlBox m₁ M₁ m₂ M₂ ⊆ admissibleControlBox m₁ M₁ m₂ M₂ := by
  rintro u ⟨h1, h2, h3, h4⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

/-- Co-stimulation drug dose `v_1(t) = u_1(t) - m_1` (`\eqref{eqn47}`, line 453). -/
def costimDose (m₁ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  u 0 - m₁

/-- Co-suppression drug dose `v_2(t) = M_2 - u_2(t)` (`\eqref{eqn47}`, line 453). -/
def cosuppDose (M₂ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  M₂ - u 1

theorem costimDose_nonneg_of_mem {m₁ M₁ m₂ M₂ : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ admissibleControlBox m₁ M₁ m₂ M₂) :
    0 ≤ costimDose m₁ u := by
  unfold costimDose; linarith [hu.1]

theorem cosuppDose_nonneg_of_mem {m₁ M₁ m₂ M₂ : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ admissibleControlBox m₁ M₁ m₂ M₂) :
    0 ≤ cosuppDose M₂ u := by
  unfold cosuppDose; linarith [hu.2.2.2]

/-- Terminal outcome cost `\phi(x(t_f)) = d_1 C(t_f) - d_2 E(t_f) + d_3 S(t_f)`
(`\eqref{eqn48}`, line 463). -/
def terminalPayoff (d₁ d₂ d₃ : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  d₁ * cancer x - d₂ * effector x + d₃ * nonEffector x

/-- Running therapeutic cost `L_1(x) = a C - b E + c S` (`\eqref{eqn49}`, line 470). -/
def therapeuticRunningCost (a b c : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  a * cancer x - b * effector x + c * nonEffector x

/-- Running quadratic drug toxicity cost `L_2(u) = c_1 v_1^2 + c_2 v_2^2`
(`\eqref{eqn50}`, line 477). -/
def toxicityRunningCost (m₁ M₂ c₁ c₂ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  c₁ * (costimDose m₁ u) ^ 2 + c₂ * (cosuppDose M₂ u) ^ 2

theorem toxicityRunningCost_nonneg {m₁ M₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (u : Fin 2 → ℝ) :
    0 ≤ toxicityRunningCost m₁ M₂ c₁ c₂ u := by
  unfold toxicityRunningCost
  positivity

/-- Total immunotherapy objective functional
`J_1(u_1, u_2) = \int_0^{t_f} (L_1(x(t)) + L_2(u(t)))\,dt + \phi(x(t_f))`
(`\eqref{eqn51}`, line 490). -/
noncomputable def immunotherapyObjective (t_f a b c m₁ M₂ c₁ c₂ d₁ d₂ d₃ : ℝ)
    (x : ℝ → Fin 5 → ℝ) (u : ℝ → Fin 2 → ℝ) : ℝ :=
  bolzaControlObjective 0 t_f
    (fun _ s v ↦ therapeuticRunningCost a b c s + toxicityRunningCost m₁ M₂ c₁ c₂ v)
    (terminalPayoff d₁ d₂ d₃) x u

end ImmunotherapyOptimalControl

/-! ### GELU activation, sliding box transformation, and NN control (`\eqref{eqn53}`) -/

section GeluAndSlidingControl

/-- Standard normal probability density function `\phi(x) = \exp(-x^2 / 2) / \sqrt{2\pi}`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- Standard normal cumulative distribution function
`\Phi(x) = 1/2 + (1 / \sqrt{2\pi}) \int_0^x \exp(-s^2 / 2)\,ds`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..x, Real.exp (-(s ^ 2) / 2)

/-- Gaussian Error Linear Unit `GELU(x) = x \Phi(x)` (line 511). -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * stdNormalCDF x

@[simp, grind =]
lemma gelu_zero : gelu 0 = 0 := by
  simp [gelu]

/-- Derivative of `stdNormalCDF` is `stdNormalPDF`. -/
theorem hasDerivAt_stdNormalCDF (x : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-(s ^ 2) / 2) := by fun_prop
  have hint : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (-(s ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2)) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hscaled := hint.const_mul (1 / Real.sqrt (2 * Real.pi))
  have hconst := (hasDerivAt_const x (1 / 2 : ℝ)).add hscaled
  refine hconst.congr_deriv ?_
  simp only [stdNormalPDF]; ring

/-- Exact derivative `GELU'(x) = \Phi(x) + x \phi(x)` of the Gaussian Error Linear Unit. -/
theorem hasDerivAt_gelu (x : ℝ) :
    HasDerivAt gelu (stdNormalCDF x + x * stdNormalPDF x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_stdNormalCDF x)
  refine h.congr_deriv ?_
  simp only [id_eq]; ring

theorem differentiable_gelu : Differentiable ℝ gelu :=
  fun x ↦ (hasDerivAt_gelu x).differentiableAt

theorem continuous_gelu : Continuous gelu :=
  differentiable_gelu.continuous

/-- Increasing sliding map `z \mapsto m + \frac{M - m}{2} (z + 1)` from `(-1, 1)` onto `(m, M)`
(`\eqref{eqn53}`, line 524). -/
noncomputable def slideUp (m M z : ℝ) : ℝ :=
  m + (M - m) / 2 * (z + 1)

/-- Decreasing sliding map `z \mapsto M + \frac{M - m}{2} (z - 1)` from `(-1, 1)` onto `(m, M)`
(`\eqref{eqn55}`, line 586). -/
noncomputable def slideDown (m M z : ℝ) : ℝ :=
  M + (M - m) / 2 * (z - 1)

/-- For any `y : ℝ` and `m < M`, `slideUp m M (Real.tanh y)` lies strictly inside `(m, M)`. -/
theorem slideUp_tanh_mem_Ioo {m M : ℝ} (hm : m < M) (y : ℝ) :
    slideUp m M (Real.tanh y) ∈ Ioo m M := by
  have hlo : -1 < Real.tanh y := Real.neg_one_lt_tanh y
  have hhi : Real.tanh y < 1 := Real.tanh_lt_one y
  have hdiff : 0 < M - m := sub_pos.mpr hm
  unfold slideUp
  constructor <;> nlinarith

/-- For any `y : ℝ` and `m < M`, `slideDown m M (Real.tanh y)` lies strictly inside `(m, M)`. -/
theorem slideDown_tanh_mem_Ioo {m M : ℝ} (hm : m < M) (y : ℝ) :
    slideDown m M (Real.tanh y) ∈ Ioo m M := by
  have hlo : -1 < Real.tanh y := Real.neg_one_lt_tanh y
  have hhi : Real.tanh y < 1 := Real.tanh_lt_one y
  have hdiff : 0 < M - m := sub_pos.mpr hm
  unfold slideDown
  constructor <;> nlinarith

/-- Predicate asserting that a `NeuralNetwork.ANN` has the `[2, 10, 10, 2]` architecture of
Section 4.2 (lines 510–529). -/
def IsTwoHiddenTenNet (net : ANN) : Prop :=
  net.dims = [2, 10, 10, 2]

/-- Neural-network immunotherapy control `(u_1(t), u_2(t))` formed by evaluating a `GELU`–`tanh`
network on `(t, t)^T` and applying the sliding box transformation (`\eqref{eqn53}`,
`\eqref{eqn55}`). -/
noncomputable def nnImmunotherapyControl (net : ANN) (hOut : net.outDim = 2)
    (m₁ M₁ m₂ M₂ t : ℝ) : Fin 2 → ℝ :=
  let raw := nnControl net gelu Real.tanh t
  ![slideUp m₁ M₁ (raw ⟨0, by omega⟩), slideDown m₂ M₂ (raw ⟨1, by omega⟩)]

private lemma realizeChainWithFinalAct_tanh_eq {m n : ℕ} (c : ANNChain m n)
    (x : Fin m → ℝ) (i : Fin n) :
    ∃ z : ℝ, realizeChainWithFinalAct gelu Real.tanh c x i = Real.tanh z := by
  induction c with
  | single L => exact ⟨L.eval x i, rfl⟩
  | cons L rest ih => exact ih (multidimAct gelu (L.eval x)) i

/-- **Automatic Strict Box Feasibility Theorem**: for any `GELU`–`tanh` neural network `net` with
2 outputs and any box `m_1 < M_1`, `m_2 < M_2`, the sliding neural-network control
`nnImmunotherapyControl` lies strictly inside `strictControlBox m_1 M_1 m_2 M_2` (and hence in
`admissibleControlBox m_1 M_1 m_2 M_2`) for all parameters and all times `t : ℝ`. -/
theorem nnImmunotherapyControl_mem_strictBox (net : ANN) (hOut : net.outDim = 2)
    {m₁ M₁ m₂ M₂ : ℝ} (h₁ : m₁ < M₁) (h₂ : m₂ < M₂) (t : ℝ) :
    nnImmunotherapyControl net hOut m₁ M₁ m₂ M₂ t ∈ strictControlBox m₁ M₁ m₂ M₂ := by
  have hex : ∀ i : Fin net.outDim, ∃ z : ℝ, nnControl net gelu Real.tanh t i = Real.tanh z :=
    fun i ↦ realizeChainWithFinalAct_tanh_eq net.chain (nnTimeInput net.inDim t) i
  obtain ⟨z₀, hz₀⟩ := hex ⟨0, by omega⟩
  obtain ⟨z₁, hz₁⟩ := hex ⟨1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [nnImmunotherapyControl, hz₀] using (slideUp_tanh_mem_Ioo h₁ z₀).1
  · simpa [nnImmunotherapyControl, hz₀] using (slideUp_tanh_mem_Ioo h₁ z₀).2
  · simpa [nnImmunotherapyControl, hz₁] using (slideDown_tanh_mem_Ioo h₂ z₁).1
  · simpa [nnImmunotherapyControl, hz₁] using (slideDown_tanh_mem_Ioo h₂ z₁).2

/-- **Counterexample to `\eqref{eqn53}` line 525**: on the Section 4.3 dosing range
`(m_1, M_1) = (1, 3)` and `(m_2, M_2) = (-3, 1)`, using `M_1, m_1` in `u_2` as printed in
line 525 (`slideDown 1 3 (Real.tanh y)`) places `u_2(t)` inside `(1, 3)`, strictly outside
`(m_2, M_2) = (-3, 1)`. -/
theorem counterexample_slideDown_typo (y : ℝ) :
    slideDown 1 3 (Real.tanh y) ∉ Ioo (-3 : ℝ) 1 := by
  have h := (slideDown_tanh_mem_Ioo (by norm_num : (1 : ℝ) < 3) y).1
  rintro ⟨_, hlt⟩
  linarith

end GeluAndSlidingControl

/-! ### Chemo-immunotherapy combination and ICD boost (`\eqref{eqn54}`–`\eqref{eqn56}`) -/

section ChemoImmunotherapy

/-- Immunogenic cell death (ICD) antigen-presentation boost multiplier
`u_A(u_3) = 1 + e_1 \tanh(-\ln u_3)` (`\eqref{eqn55}`, line 588). -/
noncomputable def icdAntigenBoost (e₁ u₃ : ℝ) : ℝ :=
  1 + e₁ * Real.tanh (-Real.log u₃)

/-- Immunogenic cell death (ICD) inflammation boost multiplier
`u_I(u_3) = 1 + e_2 \tanh(-\ln u_3)` (`\eqref{eqn55}`, line 589). -/
noncomputable def icdInflammationBoost (e₂ u₃ : ℝ) : ℝ :=
  1 + e₂ * Real.tanh (-Real.log u₃)

/-- When `e_1 > 0` and chemotherapy reduces tumor growth (`0 < u_3 < 1`), the ICD
antigen-presentation multiplier `u_A(u_3)` lies strictly in `(1, 1 + e_1)`. -/
theorem icdAntigenBoost_mem_Ioo_of_lt_one {e₁ u₃ : ℝ}
    (he₁ : 0 < e₁) (hu₃_pos : 0 < u₃) (hu₃_lt : u₃ < 1) :
    icdAntigenBoost e₁ u₃ ∈ Ioo 1 (1 + e₁) := by
  have hlog : Real.log u₃ < 0 := Real.log_neg hu₃_pos hu₃_lt
  have hpos : 0 < -Real.log u₃ := neg_pos.mpr hlog
  have ht_pos : 0 < Real.tanh (-Real.log u₃) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hpos) (Real.cosh_pos _)
  have ht_lt : Real.tanh (-Real.log u₃) < 1 := Real.tanh_lt_one _
  unfold icdAntigenBoost
  constructor <;> nlinarith

/-- When `e_2 > 0` and chemotherapy reduces tumor growth (`0 < u_3 < 1`), the ICD inflammation
multiplier `u_I(u_3)` lies strictly in `(1, 1 + e_2)`. -/
theorem icdInflammationBoost_mem_Ioo_of_lt_one {e₂ u₃ : ℝ}
    (he₂ : 0 < e₂) (hu₃_pos : 0 < u₃) (hu₃_lt : u₃ < 1) :
    icdInflammationBoost e₂ u₃ ∈ Ioo 1 (1 + e₂) := by
  have hlog : Real.log u₃ < 0 := Real.log_neg hu₃_pos hu₃_lt
  have hpos : 0 < -Real.log u₃ := neg_pos.mpr hlog
  have ht_pos : 0 < Real.tanh (-Real.log u₃) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hpos) (Real.cosh_pos _)
  have ht_lt : Real.tanh (-Real.log u₃) < 1 := Real.tanh_lt_one _
  unfold icdInflammationBoost
  constructor <;> nlinarith

/-- Right-hand side vector field of the 3-control chemo-immunotherapy ODE system
(`\eqref{eqn54}`, lines 572–578). -/
noncomputable def chemoImmunoField (p : ImmunotherapyParams) (e₁ e₂ : ℝ)
    (u : Fin 3 → ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let C := cancer x
  let A := antigen x
  let I := inflammation x
  let E := effector x
  let S := nonEffector x
  mkCancerState
    (u 2 * cancerGrowthRate p C * C - p.kappa * C * E)
    (icdAntigenBoost e₁ (u 2) * p.rA * C - p.deltaA * A)
    (icdInflammationBoost e₂ (u 2) * p.rI * C * E - p.deltaI * I)
    (-p.rE * (E - p.eStar) + u 0 * p.beta * A * I * E * S - u 1 * p.gamma * E * S)
    (-p.rS * (S - p.sStar) - u 0 * p.beta * A * I * E * S + u 1 * p.gamma * E * S)

/-- Three-control quadratic toxicity cost
`L_3(u) = c_1 (u_1 - m_1)^2 + c_2 (M_2 - u_2)^2 + c_3 (M_3 - u_3)^2` (line 605). -/
def chemoToxicityRunningCost (m₁ M₂ M₃ c₁ c₂ c₃ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  c₁ * (u 0 - m₁) ^ 2 + c₂ * (M₂ - u 1) ^ 2 + c₃ * (M₃ - u 2) ^ 2

/-- Combination chemo-immunotherapy objective functional `J_2(u_1, u_2, u_3)`
(`\eqref{eqn56}`, line 601). -/
noncomputable def chemoImmunoObjective (t_f a b c m₁ M₂ M₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ)
    (x : ℝ → Fin 5 → ℝ) (u : ℝ → Fin 3 → ℝ) : ℝ :=
  bolzaControlObjective 0 t_f
    (fun _ s v ↦ therapeuticRunningCost a b c s + chemoToxicityRunningCost m₁ M₂ M₃ c₁ c₂ c₃ v)
    (terminalPayoff d₁ d₂ d₃) x u

end ChemoImmunotherapy

/-! ### Total T-cell balance law and equilibria (`\eqref{eqn1}`, `\eqref{eqn54}`) -/

section DynamicalInvariants

/-- **Total T-cell balance law**: along any differentiable trajectory solving `\eqref{eqn1}`, the
nonlinear co-stimulation and co-suppression transition terms cancel identically in `E + S`,
yielding `d(E(t) + S(t))/dt = -r_E (E(t) - E*) - r_S (S(t) - S*)`. -/
theorem total_tcell_deriv_eq (p : ImmunotherapyParams)
    {u : ℝ → Fin 2 → ℝ} {x : ℝ → Fin 5 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (immunotherapyField p (u t) (x t)) t) :
    HasDerivAt (fun s ↦ effector (x s) + nonEffector (x s))
      (-p.rE * (effector (x t) - p.eStar) - p.rS * (nonEffector (x t) - p.sStar)) t := by
  have hE : HasDerivAt (fun s ↦ effector (x s)) (immunotherapyField p (u t) (x t) 3) t :=
    (hasDerivAt_pi.mp hx) 3
  have hS : HasDerivAt (fun s ↦ nonEffector (x s)) (immunotherapyField p (u t) (x t) 4) t :=
    (hasDerivAt_pi.mp hx) 4
  refine (hE.add hS).congr_deriv ?_
  simp only [immunotherapyField, mkCancerState]
  ring

/-- **Closed-form total T-cell relaxation law**: when `r_E = r_S` (as in `Table 1`, where
`r_E = r_S = 1.0`), `E(t) + S(t) - (E* + S*) = (E(0) + S(0) - (E* + S*)) exp(-r_E t)` for all
controls `u`. -/
theorem total_tcell_closed_form_of_equal_rates (p : ImmunotherapyParams)
    (hr : p.rE = p.rS) {u : ℝ → Fin 2 → ℝ} {x : ℝ → Fin 5 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (immunotherapyField p (u t) (x t)) t) (t : ℝ) :
    (effector (x t) + nonEffector (x t)) - (p.eStar + p.sStar) =
      ((effector (x 0) + nonEffector (x 0)) - (p.eStar + p.sStar)) * Real.exp (-p.rE * t) := by
  let z : ℝ → ℝ := fun s ↦
    ((effector (x s) + nonEffector (x s)) - (p.eStar + p.sStar)) * Real.exp (p.rE * s)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z 0 s := by
    intro s
    have h1 : HasDerivAt (fun r ↦ (effector (x r) + nonEffector (x r)) - (p.eStar + p.sStar))
        (-p.rE * ((effector (x s) + nonEffector (x s)) - (p.eStar + p.sStar))) s := by
      refine ((total_tcell_deriv_eq p (hx s)).sub_const (p.eStar + p.sStar)).congr_deriv ?_
      rw [hr]; ring
    have h2 : HasDerivAt (fun r ↦ Real.exp (p.rE * r)) (Real.exp (p.rE * s) * p.rE) s := by
      simpa using ((hasDerivAt_id s).const_mul p.rE).exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hz_const : z t = z 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hz_deriv s).differentiableAt) (fun s ↦ (hz_deriv s).deriv) t 0
  dsimp [z] at hz_const
  simp only [mul_zero, Real.exp_zero, mul_one] at hz_const
  calc (effector (x t) + nonEffector (x t)) - (p.eStar + p.sStar)
      = (((effector (x t) + nonEffector (x t)) - (p.eStar + p.sStar)) * Real.exp (p.rE * t)) *
          Real.exp (-p.rE * t) := by
        rw [mul_assoc, ← Real.exp_add]
        have : p.rE * t + -p.rE * t = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ = ((effector (x 0) + nonEffector (x 0)) - (p.eStar + p.sStar)) * Real.exp (-p.rE * t) := by
        rw [hz_const]

/-- On the tumor-free subspace `C = 0, A = 0, I = 0`, the time derivatives of `C, A, I` vanish
identically under `immunotherapyField` for every control `u` (`\eqref{eqn1}`). -/
theorem tumorFreeSubspace_invariant (p : ImmunotherapyParams) (u : Fin 2 → ℝ) (E S : ℝ) :
    cancer (immunotherapyField p u (mkCancerState 0 0 0 E S)) = 0 ∧
      antigen (immunotherapyField p u (mkCancerState 0 0 0 E S)) = 0 ∧
      inflammation (immunotherapyField p u (mkCancerState 0 0 0 E S)) = 0 := by
  simp [immunotherapyField, cancer, antigen, inflammation, mkCancerState]

/-- When co-suppression blockade completely halts effector cell dysfunction (`u_2 = 0`,
Section 4.2, line 458), the tumor-free homeostatic state `(0, 0, 0, E*, S*)` is an exact
equilibrium of `immunotherapyField` for every co-stimulation level `u_1`. -/
theorem tumorFreeEquilibrium_is_equilibrium_of_cosupp_zero (p : ImmunotherapyParams) (u₁ : ℝ) :
    immunotherapyField p ![u₁, 0] (mkCancerState 0 0 0 p.eStar p.sStar) = 0 := by
  ext i
  fin_cases i <;>
    simp [immunotherapyField, mkCancerState, cancer, antigen, inflammation, effector, nonEffector]

/-- When co-suppression blockade halts effector cell dysfunction (`u_2 = 0`, line 458), the
tumor-free homeostatic state `(0, 0, 0, E*, S*)` is also an exact equilibrium of
`chemoImmunoField` for all `u_1, u_3` and ICD weights `e_1, e_2`. -/
theorem tumorFreeEquilibrium_is_chemo_equilibrium_of_cosupp_zero (p : ImmunotherapyParams)
    (e₁ e₂ u₁ u₃ : ℝ) :
    chemoImmunoField p e₁ e₂ ![u₁, 0, u₃] (mkCancerState 0 0 0 p.eStar p.sStar) = 0 := by
  ext i
  fin_cases i <;>
    simp [chemoImmunoField, mkCancerState, cancer, antigen, inflammation, effector, nonEffector]

/-- At any equilibrium `x` of `immunotherapyField`, the total T-cell relaxation balance
`r_E (E - E*) + r_S (S - S*) = 0` holds regardless of control values `u`. -/
theorem total_tcell_balance_at_equilibrium (p : ImmunotherapyParams) (u : Fin 2 → ℝ)
    (x : Fin 5 → ℝ) (hx : immunotherapyField p u x = 0) :
    p.rE * (effector x - p.eStar) + p.rS * (nonEffector x - p.sStar) = 0 := by
  have hE : immunotherapyField p u x 3 = 0 := congrFun hx 3
  have hS : immunotherapyField p u x 4 = 0 := congrFun hx 4
  simp only [immunotherapyField, mkCancerState] at hE hS
  linarith

end DynamicalInvariants

end Papers.arxiv_2504_16035
