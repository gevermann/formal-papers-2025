module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# COVID-19 Seven-Compartment Model, Control Box, Jacobian, and Remainder Bounds

Formalizes the seven-compartment COVID-19 optimal control ODE $(S, E, I_a, I_s, H, R, D)$ on
`EuclideanSpace ℝ (Fin 7)` with nine measurable controls `u : ℝ → (Fin 9 → ℝ)` in `[0, uMax]^9`
from Kemajou-Brown et al. (`arXiv:2505.18209v1`), proved under standard Lean axioms.

## Main declarations

- `CovidParams`, `sampleCovidParams`, `sampleInitialState`: model parameters (`N > 0`, nonnegative
  rates, `0 ≤ uMax ≤ 1 / 4`) and a positive simplex witness.
- `controlBox`, `clampControl`, `IsAdmissibleControl`: compact convex box `[0, uMax]^9`,
  `1`-Lipschitz clamping, and `L^\infty([0, T], [0, uMax]^9)` admissible controls.
- `covidForce`, `covidField`, `uncontrolledCovidField`, `covidDrift`, `covidControlCol`,
  `covidControlMatrix`: dynamics, affine decomposition, mass conservation, inwardness, Lipschitz,
  and linear growth bounds.
- `covidStateJacobian`, `opNorm_covidStateJacobian_le_on_boxCube`,
  `lipschitzOnWith_covidField_boxCube`, `neg_covidStateJacobian_adjoint_apply_0`..`_6`,
  `inner_covidControlCol_0`..`_8`, `covidFieldRem`, `norm_covidFieldRem_le`,
  `aestronglyMeasurable_covidStateJacobian_comp`: Jacobian, adjoint coordinates, and quadratic
  linearization remainder bounds.

## Source correspondence

- `Optimal_Control_Max.tex` (Section `\ref{optim}`, Section 3.2):
  `\eqref{diff}` (`uncontrolledCovidField`), `\eqref{contsyst1}`/`\eqref{affine-funct}`
  (`covidField`, `covidField_eq_affine`), Theorem `\ref{control1}` `(i)`–`(ii)` (`controlBox`,
  linear growth), and adjoint coefficients (`neg_covidStateJacobian_adjoint_apply_0`..`_6`,
  `inner_covidControlCol_0`..`_8`).

## Formalization Notes

- On `[0, 1]^9`, `1 - u₁ - u₃ - u₄ - u₅` and `1 - u₇ - u₈` can become negative, breaking orthant
  invariance; `uMax ≤ 1 / 4` restores nonnegativity.
- `\eqref{diff}` includes `-(τ_{h,r} + τ_{h,d}) H` simultaneously, whereas `\eqref{contsyst1}` has
  `-(1 - u₉) τ_{h,d} H - u₉ τ_{h,r} H`, so `uncontrolledCovidField` differs from `covidDrift`
  (`u = 0`) by `± τ_{h,r} H`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_18209

private lemma sum_fin7 {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _; simp only [add_assoc]

private lemma sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
  simp only [add_assoc]

/-! ### Epidemiological parameters and admissible control box -/

section ParamsAndControls

/-- Epidemiological parameters for the seven-compartment COVID-19 optimal control model: total
population `N > 0`, nonnegative transmission and transition rates, and `0 ≤ uMax ≤ 1 / 4`. -/
structure CovidParams where
  /-- Total population size `N > 0`. -/
  N : ℝ
  hN : 0 < N
  /-- Transmission probability per contact with asymptomatic infected individuals (`ζ_{ia,s}`). -/
  zetaIaS : ℝ
  hzetaIaS : 0 ≤ zetaIaS
  /-- Transmission probability per contact with symptomatic infected individuals (`ζ_{is,s}`). -/
  zetaIsS : ℝ
  hzetaIsS : 0 ≤ zetaIsS
  /-- Transmission probability per contact with hospitalized individuals (`ζ_{h,s}`). -/
  zetaHS : ℝ
  hzetaHS : 0 ≤ zetaHS
  /-- Progression rate from exposed to asymptomatic infected (`τ_{e,ia}`). -/
  tauEIa : ℝ
  htauEIa : 0 ≤ tauEIa
  /-- Progression rate from asymptomatic to symptomatic infected (`τ_{ia,is}`). -/
  tauIaIs : ℝ
  htauIaIs : 0 ≤ tauIaIs
  /-- Recovery rate from asymptomatic infection (`τ_{ia,r}`). -/
  tauIaR : ℝ
  htauIaR : 0 ≤ tauIaR
  /-- Recovery rate from symptomatic infection (`τ_{is,r}`). -/
  tauIsR : ℝ
  htauIsR : 0 ≤ tauIsR
  /-- Hospitalization rate from symptomatic infection (`τ_{is,h}`). -/
  tauIsH : ℝ
  htauIsH : 0 ≤ tauIsH
  /-- Disease-induced mortality rate from symptomatic infection (`τ_{is,d}`). -/
  tauIsD : ℝ
  htauIsD : 0 ≤ tauIsD
  /-- Recovery rate from hospitalization (`τ_{h,r}`). -/
  tauHR : ℝ
  htauHR : 0 ≤ tauHR
  /-- Disease-induced mortality rate from hospitalization (`τ_{h,d}`). -/
  tauHD : ℝ
  htauHD : 0 ≤ tauHD
  /-- Immunity-waning rate from recovered back to susceptible (`τ_{r,s}`). -/
  tauRS : ℝ
  htauRS : 0 ≤ tauRS
  /-- Uniform upper bound `u_max ∈ [0, 1 / 4]` on each control coordinate. -/
  uMax : ℝ
  huMax0 : 0 ≤ uMax
  huMax : uMax ≤ 1 / 4

/-- Non-degenerate positive parameter set with `N = 1000` and `uMax = 1 / 4`. -/
noncomputable def sampleCovidParams : CovidParams :=
  ⟨1000, by norm_num, 1 / 10, by norm_num, 1 / 5, by norm_num, 1 / 20, by norm_num,
    1 / 4, by norm_num, 1 / 5, by norm_num, 1 / 10, by norm_num, 1 / 10, by norm_num,
    1 / 20, by norm_num, 1 / 100, by norm_num, 1 / 14, by norm_num, 1 / 50, by norm_num,
    1 / 180, by norm_num, 1 / 4, by norm_num, by norm_num⟩

/-- Non-degenerate initial state `(900, 50, 20, 15, 5, 10, 0)` on the `sampleCovidParams`
mass simplex. -/
noncomputable def sampleInitialState : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![900, 50, 20, 15, 5, 10, 0]

theorem sampleInitialState_mem_massSimplex :
    sampleInitialState ∈ ODE.massSimplex (Fin 7) sampleCovidParams.N :=
  ⟨fun i ↦ by fin_cases i <;> simp [sampleInitialState],
    by rw [sum_fin7]; simp [sampleInitialState, sampleCovidParams]; norm_num⟩

/-- Control value box `[0, uMax]^9 ⊆ (Fin 9 → ℝ)`. -/
def controlBox (uMax : ℝ) : Set (Fin 9 → ℝ) := {v | ∀ i, v i ∈ Icc 0 uMax}

lemma controlBox_def (uMax : ℝ) : controlBox uMax = {v : Fin 9 → ℝ | ∀ i, v i ∈ Icc 0 uMax} :=
  rfl
@[simp, grind =] lemma mem_controlBox_iff {uMax : ℝ} {v : Fin 9 → ℝ} :
    v ∈ controlBox uMax ↔ ∀ i, v i ∈ Icc 0 uMax := Iff.rfl
lemma zero_mem_controlBox {uMax : ℝ} (huMax : 0 ≤ uMax) : (0 : Fin 9 → ℝ) ∈ controlBox uMax :=
  fun _ ↦ ⟨le_rfl, huMax⟩
theorem convex_controlBox (uMax : ℝ) : Convex ℝ (controlBox uMax) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc 0 uMax (hx i) (hy i) ha hb hab
theorem isClosed_controlBox (uMax : ℝ) : IsClosed (controlBox uMax) := by
  have heq : controlBox uMax = ⋂ i : Fin 9, (fun v : Fin 9 → ℝ ↦ v i) ⁻¹' Icc 0 uMax := by
    ext v; simp [mem_controlBox_iff]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
theorem isCompact_controlBox (uMax : ℝ) : IsCompact (controlBox uMax) := by
  have heq : controlBox uMax = Set.pi Set.univ fun _ : Fin 9 ↦ Icc (0 : ℝ) uMax := by
    ext v; simp [mem_controlBox_iff, Pi.le_def, forall_and]
  exact heq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
theorem norm_le_of_mem_controlBox {uMax : ℝ} (huMax : 0 ≤ uMax) {v : Fin 9 → ℝ}
    (hv : v ∈ controlBox uMax) : ‖v‖ ≤ uMax :=
  (pi_norm_le_iff_of_nonneg huMax).mpr fun i ↦ by
    rw [Real.norm_of_nonneg (hv i).1]; exact (hv i).2

/-- Coordinatewise clamping projection of `v : Fin 9 → ℝ` onto `controlBox uMax`. -/
noncomputable def clampControl {uMax : ℝ} (huMax : 0 ≤ uMax) (v : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun i ↦ (Set.projIcc 0 uMax huMax (v i) : ℝ)

lemma clampControl_def {uMax : ℝ} (huMax : 0 ≤ uMax) (v : Fin 9 → ℝ) :
    clampControl huMax v = fun i ↦ (Set.projIcc 0 uMax huMax (v i) : ℝ) := rfl
@[simp, grind =] lemma clampControl_apply {uMax : ℝ} (huMax : 0 ≤ uMax) (v : Fin 9 → ℝ)
    (i : Fin 9) : clampControl huMax v i = (Set.projIcc 0 uMax huMax (v i) : ℝ) := rfl
theorem clampControl_mem_controlBox {uMax : ℝ} (huMax : 0 ≤ uMax) (v : Fin 9 → ℝ) :
    clampControl huMax v ∈ controlBox uMax := fun i ↦ (Set.projIcc 0 uMax huMax (v i)).2
theorem clampControl_eq_self {uMax : ℝ} (huMax : 0 ≤ uMax) {v : Fin 9 → ℝ}
    (hv : v ∈ controlBox uMax) : clampControl huMax v = v :=
  funext fun i ↦ congrArg Subtype.val (Set.projIcc_of_mem huMax (hv i))
theorem lipschitzWith_one_clampControl {uMax : ℝ} (huMax : 0 ≤ uMax) :
    LipschitzWith 1 (clampControl huMax) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  exact fun i ↦ ((LipschitzWith.projIcc huMax).dist_le_mul (v i) (w i)).trans
    (by simpa using dist_le_pi_dist v w i)
theorem continuous_clampControl {uMax : ℝ} (huMax : 0 ≤ uMax) : Continuous (clampControl huMax) :=
  (lipschitzWith_one_clampControl huMax).continuous

/-- Measurable `L^\infty([0, T], [0, uMax]^9)` admissible control functions. -/
def IsAdmissibleControl (uMax T : ℝ) (u : ℝ → (Fin 9 → ℝ)) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ controlBox uMax

lemma isAdmissibleControl_def (uMax T : ℝ) (u : ℝ → (Fin 9 → ℝ)) :
    IsAdmissibleControl uMax T u = (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ controlBox uMax) := rfl
@[simp, grind =] lemma isAdmissibleControl_iff {uMax T : ℝ} {u : ℝ → (Fin 9 → ℝ)} :
    IsAdmissibleControl uMax T u ↔ AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ controlBox uMax := Iff.rfl
theorem IsAdmissibleControl.const {uMax T : ℝ} {v : Fin 9 → ℝ} (hv : v ∈ controlBox uMax) :
    IsAdmissibleControl uMax T (fun _ ↦ v) :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hv⟩
theorem IsAdmissibleControl.zero {uMax T : ℝ} (huMax : 0 ≤ uMax) : IsAdmissibleControl uMax T 0 :=
  IsAdmissibleControl.const (zero_mem_controlBox huMax)
theorem IsAdmissibleControl.convex {uMax T ε : ℝ} {u v : ℝ → (Fin 9 → ℝ)}
    (hu : IsAdmissibleControl uMax T u) (hv : IsAdmissibleControl uMax T v)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsAdmissibleControl uMax T (fun t ↦ (1 - ε) • u t + ε • v t) :=
  ⟨(hu.1.const_smul (1 - ε)).add (hv.1.const_smul ε),
    by filter_upwards [hu.2, hv.2] with t htu htv
       exact convex_controlBox uMax htu htv (sub_nonneg.mpr hε1) hε0 (sub_add_cancel 1 ε)⟩
theorem IsAdmissibleControl.ite {uMax T : ℝ} {A : Set ℝ} [DecidablePred (· ∈ A)]
    {u v : ℝ → (Fin 9 → ℝ)} (hA : MeasurableSet A)
    (hu : IsAdmissibleControl uMax T u) (hv : IsAdmissibleControl uMax T v) :
    IsAdmissibleControl uMax T (fun t ↦ if t ∈ A then v t else u t) :=
  ⟨AEStronglyMeasurable.piecewise hA.nullMeasurableSet (hv.1.mono_measure Measure.restrict_le_self)
      (hu.1.mono_measure Measure.restrict_le_self),
    by filter_upwards [hu.2, hv.2] with t htu htv; split_ifs <;> assumption⟩
theorem IsAdmissibleControl.integrableOn {uMax T : ℝ} (huMax : 0 ≤ uMax)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl uMax T u) : IntegrableOn u (Icc 0 T) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := uMax)).mono' hu.1
    ((hu.2.mono fun _ ht ↦ norm_le_of_mem_controlBox huMax ht).mono fun _ h ↦ by
      simpa [Real.norm_of_nonneg huMax] using h)

end ParamsAndControls

/-! ### COVID-19 compartmental vector field and control-affine decomposition -/

section VectorField

/-- Effective force of infection `ζ_{ia,s} I_a + ζ_{is,s} I_s + ζ_{h,s} H`. -/
def covidForce (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  p.zetaIaS * x 2 + p.zetaIsS * x 3 + p.zetaHS * x 4

lemma covidForce_def (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidForce p x = p.zetaIaS * x 2 + p.zetaIsS * x 3 + p.zetaHS * x 4 := rfl
@[simp, grind =] lemma covidForce_apply (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidForce p x = p.zetaIaS * x 2 + p.zetaIsS * x 3 + p.zetaHS * x 4 := rfl
lemma covidForce_nonneg (p : CovidParams) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 7)) : 0 ≤ covidForce p x :=
  add_nonneg (add_nonneg (mul_nonneg p.hzetaIaS (hx 2)) (mul_nonneg p.hzetaIsS (hx 3)))
    (mul_nonneg p.hzetaHS (hx 4))
lemma continuous_covidForce (p : CovidParams) : Continuous (covidForce p) := by
  have hproj (i : Fin 7) : Continuous (fun x : EuclideanSpace ℝ (Fin 7) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  unfold covidForce; fun_prop

/-- Controlled seven-compartment COVID-19 vector field `f₀(x, u)` on `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def covidField (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![
    -(1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x * (x 0 / p.N) +
      (1 - u 2 - u 3 - u 4) * p.tauRS * x 5,
    (1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x * (x 0 / p.N) -
      (1 - u 5) * p.tauEIa * x 1,
    (1 - u 5) * p.tauEIa * x 1 - (1 - u 5) * (p.tauIaIs + p.tauIaR) * x 2,
    (1 - u 5) * p.tauIaIs * x 2 -
      (1 - u 6 - u 7) * (p.tauIsR + p.tauIsH + p.tauIsD) * x 3,
    (1 - u 6 - u 7) * p.tauIsH * x 3 - (1 - u 8) * p.tauHD * x 4 - u 8 * p.tauHR * x 4,
    (1 - u 6 - u 7) * p.tauIsR * x 3 + (1 - u 5) * p.tauIaR * x 2 + u 8 * p.tauHR * x 4 -
      (1 - u 2 - u 3 - u 4) * p.tauRS * x 5,
    (1 - u 8) * p.tauHD * x 4 + (1 - u 6 - u 7) * p.tauIsD * x 3
  ]

@[simp, grind =] lemma covidField_apply_0 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidField p x u 0 =
    -(1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x * (x 0 / p.N) +
      (1 - u 2 - u 3 - u 4) * p.tauRS * x 5 := rfl
@[simp, grind =] lemma covidField_apply_1 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidField p x u 1 =
    (1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x * (x 0 / p.N) -
      (1 - u 5) * p.tauEIa * x 1 := rfl
@[simp, grind =] lemma covidField_apply_2 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidField p x u 2 =
    (1 - u 5) * p.tauEIa * x 1 - (1 - u 5) * (p.tauIaIs + p.tauIaR) * x 2 := rfl
@[simp, grind =] lemma covidField_apply_3 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidField p x u 3 =
    (1 - u 5) * p.tauIaIs * x 2 -
      (1 - u 6 - u 7) * (p.tauIsR + p.tauIsH + p.tauIsD) * x 3 := rfl
@[simp, grind =] lemma covidField_apply_4 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidField p x u 4 =
    (1 - u 6 - u 7) * p.tauIsH * x 3 - (1 - u 8) * p.tauHD * x 4 - u 8 * p.tauHR * x 4 := rfl
@[simp, grind =] lemma covidField_apply_5 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidField p x u 5 =
    (1 - u 6 - u 7) * p.tauIsR * x 3 + (1 - u 5) * p.tauIaR * x 2 + u 8 * p.tauHR * x 4 -
      (1 - u 2 - u 3 - u 4) * p.tauRS * x 5 := rfl
@[simp, grind =] lemma covidField_apply_6 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidField p x u 6 =
    (1 - u 8) * p.tauHD * x 4 + (1 - u 6 - u 7) * p.tauIsD * x 3 := rfl
@[simp] lemma covidField_zero_state (p : CovidParams) (u : Fin 9 → ℝ) : covidField p 0 u = 0 := by
  ext i; fin_cases i <;> simp

/-- Uncontrolled seven-compartment COVID-19 vector field with baseline hospital recovery. -/
noncomputable def uncontrolledCovidField (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![
    -covidForce p x * (x 0 / p.N) + p.tauRS * x 5,
    covidForce p x * (x 0 / p.N) - p.tauEIa * x 1,
    p.tauEIa * x 1 - (p.tauIaIs + p.tauIaR) * x 2,
    p.tauIaIs * x 2 - (p.tauIsR + p.tauIsH + p.tauIsD) * x 3,
    p.tauIsH * x 3 - (p.tauHR + p.tauHD) * x 4,
    p.tauIsR * x 3 + p.tauIaR * x 2 + p.tauHR * x 4 - p.tauRS * x 5,
    p.tauHD * x 4 + p.tauIsD * x 3
  ]

/-- Control-affine drift term `f₁(x)` obtained at `u = 0`. -/
noncomputable def covidDrift (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![
    -covidForce p x * (x 0 / p.N) + p.tauRS * x 5,
    covidForce p x * (x 0 / p.N) - p.tauEIa * x 1,
    p.tauEIa * x 1 - (p.tauIaIs + p.tauIaR) * x 2,
    p.tauIaIs * x 2 - (p.tauIsR + p.tauIsH + p.tauIsD) * x 3,
    p.tauIsH * x 3 - p.tauHD * x 4,
    p.tauIsR * x 3 + p.tauIaR * x 2 - p.tauRS * x 5,
    p.tauHD * x 4 + p.tauIsD * x 3
  ]

@[simp, grind =] lemma covidDrift_apply_0 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x 0 = -covidForce p x * (x 0 / p.N) + p.tauRS * x 5 := rfl
@[simp, grind =] lemma covidDrift_apply_1 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x 1 = covidForce p x * (x 0 / p.N) - p.tauEIa * x 1 := rfl
@[simp, grind =] lemma covidDrift_apply_2 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x 2 = p.tauEIa * x 1 - (p.tauIaIs + p.tauIaR) * x 2 := rfl
@[simp, grind =] lemma covidDrift_apply_3 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x 3 = p.tauIaIs * x 2 - (p.tauIsR + p.tauIsH + p.tauIsD) * x 3 := rfl
@[simp, grind =] lemma covidDrift_apply_4 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x 4 = p.tauIsH * x 3 - p.tauHD * x 4 := rfl
@[simp, grind =] lemma covidDrift_apply_5 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x 5 = p.tauIsR * x 3 + p.tauIaR * x 2 - p.tauRS * x 5 := rfl
@[simp, grind =] lemma covidDrift_apply_6 (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x 6 = p.tauHD * x 4 + p.tauIsD * x 3 := rfl

theorem covidDrift_eq_covidField_zero (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    covidDrift p x = covidField p x 0 := by ext i; fin_cases i <;> simp

theorem uncontrolledCovidField_eq_covidDrift_add (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    uncontrolledCovidField p x =
      covidDrift p x + WithLp.toLp 2 ![0, 0, 0, 0, -p.tauHR * x 4, p.tauHR * x 4, 0] := by
  ext i; fin_cases i <;> simp [uncontrolledCovidField, covidDrift] <;> ring

/-- Nine columns of the control matrix `f₂(x)` in `f₀(x, u) = f₁(x) + ∑ k, u k • f₂(x) k`. -/
noncomputable def covidControlCol (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    Fin 9 → EuclideanSpace ℝ (Fin 7)
  | 0 => WithLp.toLp 2 ![covidForce p x * (x 0 / p.N), -covidForce p x * (x 0 / p.N),
      0, 0, 0, 0, 0]
  | 1 => WithLp.toLp 2 ![-covidForce p x * (x 0 / p.N), covidForce p x * (x 0 / p.N),
      0, 0, 0, 0, 0]
  | 2 => WithLp.toLp 2 ![covidForce p x * (x 0 / p.N) - p.tauRS * x 5,
      -covidForce p x * (x 0 / p.N), 0, 0, 0, p.tauRS * x 5, 0]
  | 3 => WithLp.toLp 2 ![covidForce p x * (x 0 / p.N) - p.tauRS * x 5,
      -covidForce p x * (x 0 / p.N), 0, 0, 0, p.tauRS * x 5, 0]
  | 4 => WithLp.toLp 2 ![covidForce p x * (x 0 / p.N) - p.tauRS * x 5,
      -covidForce p x * (x 0 / p.N), 0, 0, 0, p.tauRS * x 5, 0]
  | 5 => WithLp.toLp 2 ![0, p.tauEIa * x 1, -p.tauEIa * x 1 + (p.tauIaIs + p.tauIaR) * x 2,
      -p.tauIaIs * x 2, 0, -p.tauIaR * x 2, 0]
  | 6 => WithLp.toLp 2 ![0, 0, 0, (p.tauIsR + p.tauIsH + p.tauIsD) * x 3,
      -p.tauIsH * x 3, -p.tauIsR * x 3, -p.tauIsD * x 3]
  | 7 => WithLp.toLp 2 ![0, 0, 0, (p.tauIsR + p.tauIsH + p.tauIsD) * x 3,
      -p.tauIsH * x 3, -p.tauIsR * x 3, -p.tauIsD * x 3]
  | 8 => WithLp.toLp 2 ![0, 0, 0, 0, (p.tauHD - p.tauHR) * x 4, p.tauHR * x 4, -p.tauHD * x 4]

/-- Control matrix `f₂(x) : (Fin 9 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 7)` mapping `u` to
`∑ k : Fin 9, u k • covidControlCol p x k`. -/
noncomputable def covidControlMatrix (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    (Fin 9 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  ∑ k : Fin 9, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 ↦ ℝ) k).smulRight
    (covidControlCol p x k)

@[simp, grind =] lemma covidControlMatrix_apply (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : covidControlMatrix p x u = ∑ k : Fin 9, u k • covidControlCol p x k := by
  simp [covidControlMatrix]

theorem covidField_eq_affine_sum (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    covidField p x u = covidDrift p x + ∑ k : Fin 9, u k • covidControlCol p x k := by
  ext i; rw [PiLp.add_apply]
  change _ = covidDrift p x i + (EuclideanSpace.proj i) (∑ k : Fin 9, u k • covidControlCol p x k)
  rw [map_sum, sum_fin9]
  simp only [map_smul, smul_eq_mul]
  fin_cases i <;> simp [covidField, covidDrift, covidControlCol, EuclideanSpace.proj] <;> ring

/-- Control-affine decomposition `covidField p x u = covidDrift p x + covidControlMatrix p x u`. -/
theorem covidField_eq_affine (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    covidField p x u = covidDrift p x + covidControlMatrix p x u := by
  rw [covidControlMatrix_apply, covidField_eq_affine_sum]

theorem continuous_covidDrift (p : CovidParams) : Continuous (covidDrift p) := by
  have hproj (i : Fin 7) : Continuous (fun x : EuclideanSpace ℝ (Fin 7) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  have hf := continuous_covidForce p
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i <;> fun_prop

theorem continuous_covidControlCol (p : CovidParams) (k : Fin 9) :
    Continuous (fun x ↦ covidControlCol p x k) := by
  have hproj (i : Fin 7) : Continuous (fun x : EuclideanSpace ℝ (Fin 7) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  have hf := continuous_covidForce p
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases k <;> fin_cases i <;> fun_prop

/-- Smoothness (`C¹`) of the drift field `covidDrift p`. -/
theorem contDiff_covidDrift (p : CovidParams) : ContDiff ℝ 1 (covidDrift p) := by
  have hproj (i : Fin 7) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 7) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).contDiff
  have hf : ContDiff ℝ 1 (covidForce p) := by unfold covidForce; fun_prop
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;> (dsimp; fun_prop)

/-- Local Lipschitz continuity of the drift field `covidDrift p`. -/
theorem locallyLipschitz_covidDrift (p : CovidParams) : LocallyLipschitz (covidDrift p) :=
  (contDiff_covidDrift p).locallyLipschitz

/-- Smoothness (`C¹`) of each control-matrix column `covidControlCol p · k`. -/
theorem contDiff_covidControlCol (p : CovidParams) (k : Fin 9) :
    ContDiff ℝ 1 (fun x ↦ covidControlCol p x k) := by
  have hproj (i : Fin 7) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 7) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).contDiff
  have hf : ContDiff ℝ 1 (covidForce p) := by unfold covidForce; fun_prop
  fin_cases k <;>
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ by fin_cases i <;> (dsimp; fun_prop))

/-- Local Lipschitz continuity of each control-matrix column `covidControlCol p · k`. -/
theorem locallyLipschitz_covidControlCol (p : CovidParams) (k : Fin 9) :
    LocallyLipschitz (fun x ↦ covidControlCol p x k) :=
  (contDiff_covidControlCol p k).locallyLipschitz

theorem continuous_covidField_state (p : CovidParams) (u : Fin 9 → ℝ) :
    Continuous (fun x ↦ covidField p x u) := by
  simp_rw [covidField_eq_affine_sum, sum_fin9]
  have hc := continuous_covidControlCol p; have hd := continuous_covidDrift p; fun_prop

theorem continuous_covidField_control (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    Continuous (fun u ↦ covidField p x u) := by
  simp_rw [covidField_eq_affine_sum, sum_fin9]
  have ha (k : Fin 9) : Continuous (fun u : Fin 9 → ℝ ↦ u k) := continuous_apply k; fun_prop

theorem covidField_sum_eq_zero (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    ∑ i : Fin 7, covidField p x u i = 0 := by
  rw [sum_fin7]; simp only [covidField_apply_0, covidField_apply_1, covidField_apply_2,
    covidField_apply_3, covidField_apply_4, covidField_apply_5, covidField_apply_6]; ring

theorem covidDrift_sum_eq_zero (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    ∑ i : Fin 7, covidDrift p x i = 0 := by
  rw [covidDrift_eq_covidField_zero]; exact covidField_sum_eq_zero p x 0

theorem uncontrolledCovidField_sum_eq_zero (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7)) :
    ∑ i : Fin 7, uncontrolledCovidField p x i = 0 := by
  rw [sum_fin7]
  change (-covidForce p x * (x 0 / p.N) + p.tauRS * x 5) +
    (covidForce p x * (x 0 / p.N) - p.tauEIa * x 1) +
    (p.tauEIa * x 1 - (p.tauIaIs + p.tauIaR) * x 2) +
    (p.tauIaIs * x 2 - (p.tauIsR + p.tauIsH + p.tauIsD) * x 3) +
    (p.tauIsH * x 3 - (p.tauHR + p.tauHD) * x 4) +
    (p.tauIsR * x 3 + p.tauIaR * x 2 + p.tauHR * x 4 - p.tauRS * x 5) +
    (p.tauHD * x 4 + p.tauIsD * x 3) = 0; ring

private lemma one_sub_coeff_nonneg {p : CovidParams} {u : Fin 9 → ℝ}
    (hu : u ∈ controlBox p.uMax) :
    0 ≤ 1 - u 0 + u 1 - u 2 - u 3 - u 4 ∧ 0 ≤ 1 - u 2 - u 3 - u 4 ∧
      0 ≤ 1 - u 5 ∧ 0 ≤ 1 - u 6 - u 7 ∧ 0 ≤ 1 - u 8 := by
  have hle := p.huMax
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [(hu 0).2, (hu 1).1, (hu 2).2, (hu 3).2, (hu 4).2, (hu 5).2,
      (hu 6).2, (hu 7).2, (hu 8).2]

/-- Inward-pointing boundary condition on `ODE.nonnegOrthant (Fin 7)` for `covidField p · u` when
`u ∈ controlBox p.uMax`. -/
theorem covidField_inward {p : CovidParams} {u : Fin 9 → ℝ} (hu : u ∈ controlBox p.uMax)
    {x : EuclideanSpace ℝ (Fin 7)} (hx : x ∈ ODE.nonnegOrthant (Fin 7))
    (i : Fin 7) (hxi : x i = 0) : 0 ≤ covidField p x u i := by
  obtain ⟨ha, hc2, hc5, hc6, hc8⟩ := one_sub_coeff_nonneg hu
  have hF := covidForce_nonneg p hx
  fin_cases i
  · change 0 ≤ covidField p x u 0; rw [covidField_apply_0, show x 0 = 0 from hxi]
    simp only [zero_div, mul_zero, zero_add]; exact mul_nonneg (mul_nonneg hc2 p.htauRS) (hx 5)
  · change 0 ≤ covidField p x u 1; rw [covidField_apply_1, show x 1 = 0 from hxi]
    simp only [mul_zero, sub_zero]; exact mul_nonneg (mul_nonneg ha hF) (div_nonneg (hx 0) p.hN.le)
  · change 0 ≤ covidField p x u 2; rw [covidField_apply_2, show x 2 = 0 from hxi]
    simp only [mul_zero, sub_zero]; exact mul_nonneg (mul_nonneg hc5 p.htauEIa) (hx 1)
  · change 0 ≤ covidField p x u 3; rw [covidField_apply_3, show x 3 = 0 from hxi]
    simp only [mul_zero, sub_zero]; exact mul_nonneg (mul_nonneg hc5 p.htauIaIs) (hx 2)
  · change 0 ≤ covidField p x u 4; rw [covidField_apply_4, show x 4 = 0 from hxi]
    simp only [mul_zero, sub_zero]; exact mul_nonneg (mul_nonneg hc6 p.htauIsH) (hx 3)
  · change 0 ≤ covidField p x u 5; rw [covidField_apply_5, show x 5 = 0 from hxi]
    simp only [mul_zero, sub_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hc6 p.htauIsR) (hx 3))
      (mul_nonneg (mul_nonneg hc5 p.htauIaR) (hx 2)))
      (mul_nonneg (mul_nonneg (hu 8).1 p.htauHR) (hx 4))
  · change 0 ≤ covidField p x u 6; rw [covidField_apply_6]
    exact add_nonneg (mul_nonneg (mul_nonneg hc8 p.htauHD) (hx 4))
      (mul_nonneg (mul_nonneg hc6 p.htauIsD) (hx 3))

end VectorField

/-! ### Exact state Jacobian, linear growth, and uniform box Lipschitz bounds -/

section JacobianAndBounds

/-- Sum of transmission parameters `ζ_{ia,s} + ζ_{is,s} + ζ_{h,s}`. -/
def covidZetaSum (p : CovidParams) : ℝ := p.zetaIaS + p.zetaIsS + p.zetaHS

lemma covidZetaSum_nonneg (p : CovidParams) : 0 ≤ covidZetaSum p :=
  add_nonneg (add_nonneg p.hzetaIaS p.hzetaIsS) p.hzetaHS

/-- Sum of all compartmental transition parameters. -/
def covidTauSum (p : CovidParams) : ℝ :=
  p.tauEIa + p.tauIaIs + p.tauIaR + p.tauIsR + p.tauIsH + p.tauIsD + p.tauHR + p.tauHD + p.tauRS

lemma covidTauSum_nonneg (p : CovidParams) : 0 ≤ covidTauSum p := by
  unfold covidTauSum; positivity [p.htauEIa, p.htauIaIs, p.htauIaR, p.htauIsR, p.htauIsH,
    p.htauIsD, p.htauHR, p.htauHD, p.htauRS]

private lemma covidTau_part_le (p : CovidParams) :
    p.tauEIa ≤ covidTauSum p ∧ p.tauIaIs ≤ covidTauSum p ∧
      p.tauIaR ≤ covidTauSum p ∧ p.tauIsR ≤ covidTauSum p ∧
      p.tauIsH ≤ covidTauSum p ∧ p.tauIsD ≤ covidTauSum p ∧
      p.tauHR ≤ covidTauSum p ∧ p.tauHD ≤ covidTauSum p ∧ p.tauRS ≤ covidTauSum p ∧
      p.tauIaIs + p.tauIaR ≤ covidTauSum p ∧
      p.tauIsR + p.tauIsH + p.tauIsD ≤ covidTauSum p ∧
      p.tauIsR + p.tauIaR ≤ covidTauSum p ∧
      p.tauHD + p.tauIsD ≤ covidTauSum p ∧
      |p.tauHD - p.tauHR| ≤ covidTauSum p ∧
      p.tauEIa + p.tauIaIs + p.tauIaR ≤ covidTauSum p := by
  have h1 : |p.tauHD - p.tauHR| ≤ covidTauSum p := by
    rw [abs_le]; dsimp [covidTauSum]
    constructor <;> linarith [p.htauEIa, p.htauIaIs, p.htauIaR, p.htauIsR, p.htauIsH,
      p.htauIsD, p.htauHR, p.htauHD, p.htauRS]
  dsimp [covidTauSum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1, ?_⟩ <;>
    linarith [p.htauEIa, p.htauIaIs, p.htauIaR, p.htauIsR, p.htauIsH,
      p.htauIsD, p.htauHR, p.htauHD, p.htauRS]

private lemma norm_le_three_mul_of_coord_le {v : EuclideanSpace ℝ (Fin 7)} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i : Fin 7, |v i| ≤ C) : ‖v‖ ≤ 3 * C := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hC), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin 7, (v i) ^ 2
    _ ≤ ∑ _i : Fin 7, C ^ 2 := Finset.sum_le_sum fun i _ ↦
        (sq_abs (v i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2)
    _ = 7 * C ^ 2 := by simp
    _ ≤ (3 * C) ^ 2 := by nlinarith [sq_nonneg C]

private lemma norm_toLp7_le {a₀ a₁ a₂ a₃ a₄ a₅ a₆ C : ℝ} (hC : 0 ≤ C)
    (h0 : |a₀| ≤ C) (h1 : |a₁| ≤ C) (h2 : |a₂| ≤ C) (h3 : |a₃| ≤ C)
    (h4 : |a₄| ≤ C) (h5 : |a₅| ≤ C) (h6 : |a₆| ≤ C) :
    ‖WithLp.toLp 2 ![a₀, a₁, a₂, a₃, a₄, a₅, a₆]‖ ≤ 3 * C := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hC),
    EuclideanSpace.real_norm_sq_eq, sum_fin7]
  change a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 ≤ (3 * C) ^ 2
  have sq_le (a : ℝ) (h : |a| ≤ C) : a ^ 2 ≤ C ^ 2 :=
    (sq_abs a).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  nlinarith [sq_le a₀ h0, sq_le a₁ h1, sq_le a₂ h2, sq_le a₃ h3,
    sq_le a₄ h4, sq_le a₅ h5, sq_le a₆ h6, sq_nonneg C]

private lemma toLp7_sub (a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₀ b₁ b₂ b₃ b₄ b₅ b₆ : ℝ) :
    WithLp.toLp 2 ![a₀, a₁, a₂, a₃, a₄, a₅, a₆] -
      WithLp.toLp 2 ![b₀, b₁, b₂, b₃, b₄, b₅, b₆] =
    WithLp.toLp 2 ![a₀ - b₀, a₁ - b₁, a₂ - b₂, a₃ - b₃, a₄ - b₄, a₅ - b₅, a₆ - b₆] := by
  ext i; fin_cases i <;> rfl

/-- Coordinate basis rank-one operator `y ↦ y j • eᵢ` on `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def basisMat7 (i j : Fin 7) :
    EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) j).smulRight (EuclideanSpace.single i (1 : ℝ))

lemma basisMat7_apply (i j : Fin 7) (y : EuclideanSpace ℝ (Fin 7)) (k : Fin 7) :
    basisMat7 i j y k = if k = i then y j else 0 := by
  simp [basisMat7, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, eq_comm]

/-- Exact spatial Jacobian `D_x (covidField p · u) x` on `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def covidStateJacobian (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  let a := (1 - u 0 + u 1 - u 2 - u 3 - u 4) / p.N;
  let lam := covidForce p x;
  let b2 := (1 - u 2 - u 3 - u 4) * p.tauRS;
  let b5 := 1 - u 5; let b6 := 1 - u 6 - u 7; let b8 := 1 - u 8;
  -(a * lam) • basisMat7 0 0 - (a * x 0 * p.zetaIaS) • basisMat7 0 2 -
      (a * x 0 * p.zetaIsS) • basisMat7 0 3 - (a * x 0 * p.zetaHS) • basisMat7 0 4 +
      b2 • basisMat7 0 5 +
    (a * lam) • basisMat7 1 0 - (b5 * p.tauEIa) • basisMat7 1 1 +
      (a * x 0 * p.zetaIaS) • basisMat7 1 2 + (a * x 0 * p.zetaIsS) • basisMat7 1 3 +
      (a * x 0 * p.zetaHS) • basisMat7 1 4 +
    (b5 * p.tauEIa) • basisMat7 2 1 - (b5 * (p.tauIaIs + p.tauIaR)) • basisMat7 2 2 +
    (b5 * p.tauIaIs) • basisMat7 3 2 -
      (b6 * (p.tauIsR + p.tauIsH + p.tauIsD)) • basisMat7 3 3 +
    (b6 * p.tauIsH) • basisMat7 4 3 - (b8 * p.tauHD + u 8 * p.tauHR) • basisMat7 4 4 +
    (b5 * p.tauIaR) • basisMat7 5 2 + (b6 * p.tauIsR) • basisMat7 5 3 +
      (u 8 * p.tauHR) • basisMat7 5 4 - b2 • basisMat7 5 5 +
    (b6 * p.tauIsD) • basisMat7 6 3 + (b8 * p.tauHD) • basisMat7 6 4

lemma covidStateJacobian_apply (p : CovidParams) (x y : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) (k : Fin 7) :
    covidStateJacobian p x u y k =
      ((let a := (1 - u 0 + u 1 - u 2 - u 3 - u 4) / p.N;
        let lam := covidForce p x; let b2 := (1 - u 2 - u 3 - u 4) * p.tauRS;
        let b5 := 1 - u 5; let b6 := 1 - u 6 - u 7; let b8 := 1 - u 8;
        ![-a * (lam * y 0 + x 0 * covidForce p y) + b2 * y 5,
          a * (lam * y 0 + x 0 * covidForce p y) - b5 * p.tauEIa * y 1,
          b5 * p.tauEIa * y 1 - b5 * (p.tauIaIs + p.tauIaR) * y 2,
          b5 * p.tauIaIs * y 2 - b6 * (p.tauIsR + p.tauIsH + p.tauIsD) * y 3,
          b6 * p.tauIsH * y 3 - (b8 * p.tauHD + u 8 * p.tauHR) * y 4,
          b6 * p.tauIsR * y 3 + b5 * p.tauIaR * y 2 + u 8 * p.tauHR * y 4 - b2 * y 5,
          b8 * p.tauHD * y 4 + b6 * p.tauIsD * y 3]) k) := by
  fin_cases k <;>
    (simp only [covidStateJacobian, add_apply, sub_apply, smul_apply, PiLp.add_apply,
       PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisMat7_apply, covidForce_apply,
       Fin.isValue]; norm_num)
  all_goals ring

private lemma abs_coeff_a_le {p : CovidParams} {u : Fin 9 → ℝ} (hu : u ∈ controlBox p.uMax) :
    |1 - u 0 + u 1 - u 2 - u 3 - u 4| ≤ 2 := by
  obtain ⟨ha, _⟩ := one_sub_coeff_nonneg hu
  have hle := p.huMax; rw [abs_of_nonneg ha]
  linarith [(hu 0).1, (hu 1).2, (hu 2).1, (hu 3).1, (hu 4).1]

private lemma abs_unit_coeff_bounds {p : CovidParams} {u : Fin 9 → ℝ} (hu : u ∈ controlBox p.uMax) :
    |1 - u 2 - u 3 - u 4| ≤ 1 ∧ |1 - u 5| ≤ 1 ∧ |1 - u 6 - u 7| ≤ 1 ∧
      |1 - u 8| ≤ 1 ∧ |u 8| ≤ 1 := by
  obtain ⟨_, hc2, hc5, hc6, hc8⟩ := one_sub_coeff_nonneg hu
  have hle := p.huMax; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg hc2]; linarith [(hu 2).1, (hu 3).1, (hu 4).1]
  · rw [abs_of_nonneg hc5]; linarith [(hu 5).1]
  · rw [abs_of_nonneg hc6]; linarith [(hu 6).1, (hu 7).1]
  · rw [abs_of_nonneg hc8]; linarith [(hu 8).1]
  · rw [abs_of_nonneg (hu 8).1]; linarith [(hu 8).2]

private lemma abs_covidForce_le (p : CovidParams) (z : EuclideanSpace ℝ (Fin 7)) :
    |covidForce p z| ≤ covidZetaSum p * ‖z‖ := by
  have hcoord (i : Fin 7) : |z i| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  dsimp only [covidForce, covidZetaSum]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul, abs_of_nonneg p.hzetaIaS]) (by rw [abs_mul, abs_of_nonneg p.hzetaIsS])))
    (by rw [abs_mul, abs_of_nonneg p.hzetaHS]))).trans ?_
  nlinarith [p.hzetaIaS, p.hzetaIsS, p.hzetaHS, hcoord 2, hcoord 3, hcoord 4]

/-- Operator norm bound for `covidStateJacobian p x u` on
`ODE.boxCube (Fin 7) 0 p.N × controlBox p.uMax`. -/
def covidJacBound (p : CovidParams) : ℝ := 12 * covidZetaSum p + 3 * covidTauSum p

lemma covidJacBound_nonneg (p : CovidParams) : 0 ≤ covidJacBound p := by
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  unfold covidJacBound; positivity

theorem opNorm_covidStateJacobian_le_on_boxCube {p : CovidParams}
    {x : EuclideanSpace ℝ (Fin 7)} (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N)
    {u : Fin 9 → ℝ} (hu : u ∈ controlBox p.uMax) :
    ‖covidStateJacobian p x u‖ ≤ covidJacBound p := by
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  have ha : |(1 - u 0 + u 1 - u 2 - u 3 - u 4) / p.N| ≤ 2 / p.N := by
    rw [abs_div, abs_of_pos p.hN]; exact div_le_div_of_nonneg_right (abs_coeff_a_le hu) p.hN.le
  obtain ⟨hb2, hb5, hb6, hb8, hu8⟩ := abs_unit_coeff_bounds hu
  have hlam : |covidForce p x| ≤ covidZetaSum p * p.N := by
    rw [abs_of_nonneg (covidForce_nonneg p fun i ↦ (hx i).1)]
    dsimp only [covidForce, covidZetaSum]
    nlinarith [p.hzetaIaS, p.hzetaIsS, p.hzetaHS, (hx 2).2, (hx 3).2, (hx 4).2]
  have hx0 : |x 0| ≤ p.N := by rw [abs_of_nonneg (hx 0).1]; exact (hx 0).2
  refine ContinuousLinearMap.opNorm_le_bound _ (covidJacBound_nonneg p) fun y ↦ ?_
  have hy (i : Fin 7) : |y i| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hFy := abs_covidForce_le p y
  have hmul : ∀ {c τ : ℝ} {i : Fin 7}, |c| ≤ 1 → 0 ≤ τ → |c * τ * y i| ≤ τ * ‖y‖ :=
    fun {c τ i} hc hτ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg hτ]
      exact mul_le_mul (mul_le_of_le_one_left hτ hc) (hy i) (abs_nonneg _) hτ
  have ha_term : |(1 - u 0 + u 1 - u 2 - u 3 - u 4) / p.N *
      (covidForce p x * y 0 + x 0 * covidForce p y)| ≤ 4 * covidZetaSum p * ‖y‖ := by
    have hbr1 : |covidForce p x * y 0| ≤ covidZetaSum p * p.N * ‖y‖ := by
      rw [abs_mul]; exact mul_le_mul hlam (hy 0) (abs_nonneg _) (mul_nonneg hZ p.hN.le)
    have hbr2 : |x 0 * covidForce p y| ≤ p.N * (covidZetaSum p * ‖y‖) := by
      rw [abs_mul]; exact mul_le_mul hx0 hFy (abs_nonneg _) p.hN.le
    have hbr : |covidForce p x * y 0 + x 0 * covidForce p y| ≤ 2 * covidZetaSum p * ‖y‖ * p.N :=
      (abs_add_le _ _).trans (by linarith)
    rw [abs_mul]
    exact (mul_le_mul ha hbr (abs_nonneg _) (div_nonneg zero_le_two p.hN.le)).trans_eq
      (by field_simp [p.hN.ne']; ring)
  have hτ_bd (s : ℝ) (h : s ≤ covidTauSum p) : s * ‖y‖ ≤ covidTauSum p * ‖y‖ :=
    mul_le_mul_of_nonneg_right h (norm_nonneg y)
  have hZ_bd : 0 ≤ 4 * covidZetaSum p * ‖y‖ := mul_nonneg (by positivity) (norm_nonneg y)
  rw [covidJacBound, show (12 * covidZetaSum p + 3 * covidTauSum p) * ‖y‖ =
    3 * ((4 * covidZetaSum p + covidTauSum p) * ‖y‖) by ring]
  refine norm_le_three_mul_of_coord_le (mul_nonneg (by positivity) (norm_nonneg _)) fun k ↦ ?_
  fin_cases k <;> rw [covidStateJacobian_apply] <;> dsimp only
  · have h2 := hτ_bd p.tauRS (covidTau_part_le p).2.2.2.2.2.2.2.2.1
    have h1 : |(-((1 - u 0 + u 1 - u 2 - u 3 - u 4) / p.N) *
        (covidForce p x * y 0 + x 0 * covidForce p y))| ≤ 4 * covidZetaSum p * ‖y‖ := by
      simpa only [neg_mul, abs_neg] using ha_term
    exact ((abs_add_le _ _).trans (add_le_add h1 (hmul hb2 p.htauRS (i := 5)))).trans
      (by linarith)
  · have h2 := hτ_bd p.tauEIa (covidTau_part_le p).1
    exact ((abs_sub _ _).trans (add_le_add ha_term (hmul hb5 p.htauEIa (i := 1)))).trans
      (by linarith)
  · have h2 := hτ_bd (p.tauEIa + p.tauIaIs + p.tauIaR)
      (covidTau_part_le p).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hsum : |(1 - u 5) * p.tauEIa * y 1 - (1 - u 5) * (p.tauIaIs + p.tauIaR) * y 2| ≤
        (p.tauEIa + p.tauIaIs + p.tauIaR) * ‖y‖ :=
      ((abs_sub _ _).trans (add_le_add (hmul hb5 p.htauEIa (i := 1))
        (hmul hb5 (add_nonneg p.htauIaIs p.htauIaR) (i := 2)))).trans_eq (by ring)
    exact hsum.trans (by linarith)
  · have h2 := hτ_bd (p.tauIaIs + (p.tauIsR + p.tauIsH + p.tauIsD))
      (by dsimp [covidTauSum]; linarith [p.htauEIa, p.htauIaR, p.htauHR, p.htauHD, p.htauRS])
    have h3 : 0 ≤ p.tauIsR + p.tauIsH + p.tauIsD := by positivity [p.htauIsR, p.htauIsH, p.htauIsD]
    have hsum : |(1 - u 5) * p.tauIaIs * y 2 -
        (1 - u 6 - u 7) * (p.tauIsR + p.tauIsH + p.tauIsD) * y 3| ≤
        (p.tauIaIs + (p.tauIsR + p.tauIsH + p.tauIsD)) * ‖y‖ :=
      ((abs_sub _ _).trans (add_le_add (hmul hb5 p.htauIaIs (i := 2))
        (hmul hb6 h3 (i := 3)))).trans_eq (by ring)
    exact hsum.trans (by linarith)
  · have hB : |((1 - u 8) * p.tauHD + u 8 * p.tauHR) * y 4| ≤ (p.tauHD + p.tauHR) * ‖y‖ := by
      rw [show ((1 - u 8) * p.tauHD + u 8 * p.tauHR) * y 4 =
        (1 - u 8) * p.tauHD * y 4 + u 8 * p.tauHR * y 4 by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hmul hb8 p.htauHD (i := 4))
        (hmul hu8 p.htauHR (i := 4))).trans_eq (by ring))
    have h2 := hτ_bd (p.tauIsH + (p.tauHD + p.tauHR))
      (by dsimp [covidTauSum]; linarith [p.htauEIa, p.htauIaIs, p.htauIaR, p.htauIsR, p.htauIsD,
        p.htauRS])
    have hsum : |(1 - u 6 - u 7) * p.tauIsH * y 3 -
        ((1 - u 8) * p.tauHD + u 8 * p.tauHR) * y 4| ≤ (p.tauIsH + (p.tauHD + p.tauHR)) * ‖y‖ :=
      ((abs_sub _ _).trans (add_le_add (hmul hb6 p.htauIsH (i := 3)) hB)).trans_eq (by ring)
    exact hsum.trans (by linarith)
  · have h2 := hτ_bd (p.tauIsR + p.tauIaR + p.tauHR + p.tauRS)
      (by dsimp [covidTauSum]; linarith [p.htauEIa, p.htauIaIs, p.htauIsH, p.htauIsD, p.htauHD])
    have hsum : |(1 - u 6 - u 7) * p.tauIsR * y 3 + (1 - u 5) * p.tauIaR * y 2 +
        u 8 * p.tauHR * y 4 - (1 - u 2 - u 3 - u 4) * p.tauRS * y 5| ≤
        (p.tauIsR + p.tauIaR + p.tauHR + p.tauRS) * ‖y‖ :=
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hmul hb6 p.htauIsR (i := 3))
          (hmul hb5 p.htauIaR (i := 2)))) (hmul hu8 p.htauHR (i := 4))))
        (hmul hb2 p.htauRS (i := 5)))).trans_eq (by ring)
    exact hsum.trans (by linarith)
  · have h2 := hτ_bd (p.tauHD + p.tauIsD) (covidTau_part_le p).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsum : |(1 - u 8) * p.tauHD * y 4 + (1 - u 6 - u 7) * p.tauIsD * y 3| ≤
        (p.tauHD + p.tauIsD) * ‖y‖ :=
      ((abs_add_le _ _).trans (add_le_add (hmul hb8 p.htauHD (i := 4))
        (hmul hb6 p.htauIsD (i := 3)))).trans_eq (by ring)
    exact hsum.trans (by linarith)

/-- Exact quadratic Taylor remainder for the state variable of `covidField`. -/
noncomputable def covidQuadRem (p : CovidParams) (x₀ x₁ : EuclideanSpace ℝ (Fin 7))
    (u₀ : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 7) :=
  let q := (1 - u₀ 0 + u₀ 1 - u₀ 2 - u₀ 3 - u₀ 4) *
    (covidForce p (x₁ - x₀) * ((x₁ - x₀) 0 / p.N))
  WithLp.toLp 2 ![-q, q, 0, 0, 0, 0, 0]

lemma covidField_sub_eq_jacobian_add_quadRem (p : CovidParams)
    (x₀ x₁ : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    covidField p x₁ u - covidField p x₀ u =
      covidStateJacobian p x₀ u (x₁ - x₀) + covidQuadRem p x₀ x₁ u := by
  ext i; fin_cases i
  · change covidField p x₁ u 0 - covidField p x₀ u 0 =
      covidStateJacobian p x₀ u (x₁ - x₀) 0 + covidQuadRem p x₀ x₁ u 0
    rw [covidField_apply_0, covidField_apply_0, covidStateJacobian_apply]
    simp only [covidQuadRem, covidForce_apply, PiLp.sub_apply, Matrix.cons_val_zero]
    field_simp [p.hN.ne']; ring
  · change covidField p x₁ u 1 - covidField p x₀ u 1 =
      covidStateJacobian p x₀ u (x₁ - x₀) 1 + covidQuadRem p x₀ x₁ u 1
    rw [covidField_apply_1, covidField_apply_1, covidStateJacobian_apply]
    simp only [covidQuadRem, covidForce_apply, PiLp.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]; field_simp [p.hN.ne']; ring
  · change covidField p x₁ u 2 - covidField p x₀ u 2 =
      covidStateJacobian p x₀ u (x₁ - x₀) 2 + covidQuadRem p x₀ x₁ u 2
    rw [covidField_apply_2, covidField_apply_2, covidStateJacobian_apply]
    simp only [covidQuadRem, PiLp.sub_apply, Matrix.cons_val]; ring
  · change covidField p x₁ u 3 - covidField p x₀ u 3 =
      covidStateJacobian p x₀ u (x₁ - x₀) 3 + covidQuadRem p x₀ x₁ u 3
    rw [covidField_apply_3, covidField_apply_3, covidStateJacobian_apply]
    simp only [covidQuadRem, PiLp.sub_apply, Matrix.cons_val]; ring
  · change covidField p x₁ u 4 - covidField p x₀ u 4 =
      covidStateJacobian p x₀ u (x₁ - x₀) 4 + covidQuadRem p x₀ x₁ u 4
    rw [covidField_apply_4, covidField_apply_4, covidStateJacobian_apply]
    simp only [covidQuadRem, PiLp.sub_apply, Matrix.cons_val]; ring
  · change covidField p x₁ u 5 - covidField p x₀ u 5 =
      covidStateJacobian p x₀ u (x₁ - x₀) 5 + covidQuadRem p x₀ x₁ u 5
    rw [covidField_apply_5, covidField_apply_5, covidStateJacobian_apply]
    simp only [covidQuadRem, PiLp.sub_apply, Matrix.cons_val]; ring
  · change covidField p x₁ u 6 - covidField p x₀ u 6 =
      covidStateJacobian p x₀ u (x₁ - x₀) 6 + covidQuadRem p x₀ x₁ u 6
    rw [covidField_apply_6, covidField_apply_6, covidStateJacobian_apply]
    simp only [covidQuadRem, PiLp.sub_apply, Matrix.cons_val]; ring

private lemma norm_quadVec_le {q B : ℝ} (hB : 0 ≤ B) (hq : |q| ≤ B) :
    ‖WithLp.toLp 2 ![-q, q, 0, 0, 0, 0, 0]‖ ≤ 2 * B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hB), EuclideanSpace.real_norm_sq_eq,
    sum_fin7]
  change (-q) ^ 2 + q ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ (2 * B) ^ 2
  have hsq : q ^ 2 ≤ B ^ 2 := (sq_abs q).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hq 2)
  nlinarith

private lemma norm_covidQuadRem_le (p : CovidParams) (x₀ x₁ : EuclideanSpace ℝ (Fin 7))
    (u₀ : Fin 9 → ℝ) :
    ‖covidQuadRem p x₀ x₁ u₀‖ ≤
      2 * (1 + 5 * ‖u₀‖) * (covidZetaSum p / p.N) * ‖x₁ - x₀‖ ^ 2 := by
  set δx := x₁ - x₀
  have hcoord0 : |δx 0| / p.N ≤ ‖δx‖ / p.N :=
    div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le δx 0) p.hN.le
  have hq : |covidForce p δx * (δx 0 / p.N)| ≤ (covidZetaSum p / p.N) * ‖δx‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos p.hN]
    exact (mul_le_mul (abs_covidForce_le p δx) hcoord0 (div_nonneg (abs_nonneg _) p.hN.le)
      (mul_nonneg (covidZetaSum_nonneg p) (norm_nonneg _))).trans_eq (by ring)
  have huc : |1 - u₀ 0 + u₀ 1 - u₀ 2 - u₀ 3 - u₀ 4| ≤ 1 + 5 * ‖u₀‖ := by
    have hu (i : Fin 9) : |u₀ i| ≤ ‖u₀‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm u₀ i
    have h0 := abs_sub (1 : ℝ) (u₀ 0)
    have h1 := abs_add_le (1 - u₀ 0) (u₀ 1); have h2 := abs_sub (1 - u₀ 0 + u₀ 1) (u₀ 2)
    have h3 := abs_sub (1 - u₀ 0 + u₀ 1 - u₀ 2) (u₀ 3)
    have h4 := abs_sub (1 - u₀ 0 + u₀ 1 - u₀ 2 - u₀ 3) (u₀ 4)
    simp only [abs_one] at h0; linarith [hu 0, hu 1, hu 2, hu 3, hu 4]
  have hZ := covidZetaSum_nonneg p
  have hB : 0 ≤ (1 + 5 * ‖u₀‖) * (covidZetaSum p / p.N) * ‖δx‖ ^ 2 := by positivity [p.hN]
  have hq_le : |(1 - u₀ 0 + u₀ 1 - u₀ 2 - u₀ 3 - u₀ 4) * (covidForce p δx * (δx 0 / p.N))| ≤
      (1 + 5 * ‖u₀‖) * (covidZetaSum p / p.N) * ‖δx‖ ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul huc hq (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_quadVec_le hB hq_le).trans_eq (by ring)

theorem hasFDerivAt_covidField_state (p : CovidParams) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : HasFDerivAt (fun z ↦ covidField p z u) (covidStateJacobian p x u) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set C := 2 * (1 + 5 * ‖u‖) * (covidZetaSum p / p.N)
  have hC : 0 ≤ C := by have hZ := covidZetaSum_nonneg p; positivity [p.hN]
  have hbig : (fun h : EuclideanSpace ℝ (Fin 7) ↦
      covidField p (x + h) u - covidField p x u - covidStateJacobian p x u h) =O[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin 7) ↦ ‖h‖ * ‖h‖) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun h ↦ ?_⟩
    have h1 := norm_covidQuadRem_le p x (x + h) u; rw [add_sub_cancel_left] at h1
    have heq : covidField p (x + h) u - covidField p x u - covidStateJacobian p x u h =
        covidQuadRem p x (x + h) u := by
      rw [covidField_sub_eq_jacobian_add_quadRem, add_sub_cancel_left]; abel
    rw [heq, Real.norm_of_nonneg (mul_self_nonneg ‖h‖)]; simpa only [sq] using h1
  refine hbig.trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have hnorm0 : Tendsto (fun h : EuclideanSpace ℝ (Fin 7) ↦ ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 7))
  exact (hnorm0.eventually (Iio_mem_nhds hc)).mono fun h hh ↦ by
    rw [Real.norm_of_nonneg (mul_self_nonneg ‖h‖)]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Uniform spatial Lipschitz constant for `covidField p · u` on `ODE.boxCube (Fin 7) 0 p.N` across
all `u ∈ controlBox p.uMax`. -/
noncomputable def covidLipBound (p : CovidParams) : ℝ≥0 :=
  (16 * covidZetaSum p + 3 * covidTauSum p).toNNReal

lemma coe_covidLipBound (p : CovidParams) :
    (covidLipBound p : ℝ) = 16 * covidZetaSum p + 3 * covidTauSum p :=
  Real.coe_toNNReal _ (add_nonneg (mul_nonneg (by norm_num) (covidZetaSum_nonneg p))
    (mul_nonneg (by norm_num) (covidTauSum_nonneg p)))

theorem lipschitzOnWith_covidField_boxCube {p : CovidParams} {u : Fin 9 → ℝ}
    (hu : u ∈ controlBox p.uMax) :
    LipschitzOnWith (covidLipBound p) (fun x ↦ covidField p x u) (ODE.boxCube (Fin 7) 0 p.N) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_covidLipBound, covidField_sub_eq_jacobian_add_quadRem]
  have hjac : ‖covidStateJacobian p y u (x - y)‖ ≤ covidJacBound p * ‖x - y‖ :=
    ((covidStateJacobian p y u).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (opNorm_covidStateJacobian_le_on_boxCube hy hu) (norm_nonneg _))
  have hxy0 : |(x - y) 0 / p.N| ≤ 1 := by
    rw [abs_div, abs_of_pos p.hN, div_le_one p.hN, PiLp.sub_apply, abs_le]
    exact ⟨by linarith [(hx 0).1, (hy 0).2], by linarith [(hx 0).2, (hy 0).1]⟩
  have hZ := covidZetaSum_nonneg p
  have hq_abs : |(1 - u 0 + u 1 - u 2 - u 3 - u 4) * (covidForce p (x - y) * ((x - y) 0 / p.N))| ≤
      2 * covidZetaSum p * ‖x - y‖ := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (abs_coeff_a_le hu) (mul_le_mul (abs_covidForce_le p (x - y)) hxy0
      (abs_nonneg _) (mul_nonneg hZ (norm_nonneg _))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      zero_le_two).trans_eq (by ring)
  have hq : ‖covidQuadRem p y x u‖ ≤ 4 * covidZetaSum p * ‖x - y‖ :=
    (norm_quadVec_le (mul_nonneg (mul_nonneg zero_le_two hZ) (norm_nonneg _)) hq_abs).trans_eq
      (by ring)
  have htot := (norm_add_le _ _).trans (add_le_add hjac hq)
  dsimp only [covidJacBound] at htot; linarith

private lemma covidForce_mul_div_le_on_boxCube {p : CovidParams} {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N) :
    covidForce p x * (x 0 / p.N) ≤ covidZetaSum p * p.N := by
  have h01 : x 0 / p.N ≤ 1 := (div_le_one p.hN).mpr (hx 0).2
  have hF_nn : 0 ≤ covidForce p x := covidForce_nonneg p fun i ↦ (hx i).1
  have hF_le : covidForce p x ≤ covidZetaSum p * p.N := by
    dsimp only [covidForce, covidZetaSum]
    nlinarith [p.hzetaIaS, p.hzetaIsS, p.hzetaHS, (hx 2).2, (hx 3).2, (hx 4).2]
  exact (mul_le_mul_of_nonneg_left h01 hF_nn).trans (by simpa using hF_le)

/-- Linear-in-`N` norm bound constant `3 * (covidZetaSum p + covidTauSum p)` for `covidDrift p`
on `ODE.boxCube (Fin 7) 0 p.N`. -/
def covidDriftBound (p : CovidParams) : ℝ := 3 * (covidZetaSum p + covidTauSum p)
lemma covidDriftBound_nonneg (p : CovidParams) : 0 ≤ covidDriftBound p := by
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  unfold covidDriftBound; positivity

/-- Linear-in-`N` operator norm bound constant `27 * (covidZetaSum p + covidTauSum p) * p.N` for
`covidControlMatrix p` on `ODE.boxCube (Fin 7) 0 p.N`. -/
def covidControlOpBound (p : CovidParams) : ℝ := 27 * (covidZetaSum p + covidTauSum p) * p.N
lemma covidControlOpBound_nonneg (p : CovidParams) : 0 ≤ covidControlOpBound p := by
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  unfold covidControlOpBound; positivity [p.hN]

private lemma abs_sub_le_of_nonneg_le {a b M : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ M)
    (hb0 : 0 ≤ b) (hb : b ≤ M) : |a - b| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform norm bound on `covidDrift` over the compartmental state box `[0, p.N]^7`. -/
theorem norm_covidDrift_le_linear {p : CovidParams} {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N) : ‖covidDrift p x‖ ≤ covidDriftBound p * p.N := by
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  set M := (covidZetaSum p + covidTauSum p) * p.N
  have hM : 0 ≤ M := mul_nonneg (add_nonneg hZ hT) p.hN.le
  have hInf_nn : 0 ≤ covidForce p x * (x 0 / p.N) :=
    mul_nonneg (covidForce_nonneg p fun i ↦ (hx i).1) (div_nonneg (hx 0).1 p.hN.le)
  have hInf_le : covidForce p x * (x 0 / p.N) ≤ M :=
    (covidForce_mul_div_le_on_boxCube hx).trans (by dsimp [M]; nlinarith [hT, p.hN])
  have ht (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ covidTauSum p) (i : Fin 7) :
      0 ≤ c * x i ∧ c * x i ≤ M :=
    ⟨mul_nonneg hc0 (hx i).1, (mul_le_mul hc (hx i).2 (hx i).1 hT).trans
      (by dsimp [M]; nlinarith [hZ, p.hN])⟩
  obtain ⟨hEIa, hIaIs, _, hIsR, hIsH, hIsD, _, hHD, hRS, hIa, hIs, hIR, hHD_D, _, _⟩ :=
    covidTau_part_le p
  rw [covidDriftBound, show 3 * (covidZetaSum p + covidTauSum p) * p.N = 3 * M by dsimp [M]; ring]
  unfold covidDrift; refine norm_toLp7_le hM ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show -covidForce p x * (x 0 / p.N) + p.tauRS * x 5 =
      p.tauRS * x 5 - covidForce p x * (x 0 / p.N) by ring]
    exact abs_sub_le_of_nonneg_le (ht _ p.htauRS hRS 5).1 (ht _ p.htauRS hRS 5).2 hInf_nn hInf_le
  · exact abs_sub_le_of_nonneg_le hInf_nn hInf_le (ht _ p.htauEIa hEIa 1).1
      (ht _ p.htauEIa hEIa 1).2
  · exact abs_sub_le_of_nonneg_le (ht _ p.htauEIa hEIa 1).1 (ht _ p.htauEIa hEIa 1).2
      (ht _ (add_nonneg p.htauIaIs p.htauIaR) hIa 2).1
      (ht _ (add_nonneg p.htauIaIs p.htauIaR) hIa 2).2
  · exact abs_sub_le_of_nonneg_le (ht _ p.htauIaIs hIaIs 2).1 (ht _ p.htauIaIs hIaIs 2).2
      (ht _ (by positivity [p.htauIsR, p.htauIsH, p.htauIsD]) hIs 3).1
      (ht _ (by positivity [p.htauIsR, p.htauIsH, p.htauIsD]) hIs 3).2
  · exact abs_sub_le_of_nonneg_le (ht _ p.htauIsH hIsH 3).1 (ht _ p.htauIsH hIsH 3).2
      (ht _ p.htauHD hHD 4).1 (ht _ p.htauHD hHD 4).2
  · have h1 : 0 ≤ p.tauIsR * x 3 + p.tauIaR * x 2 ∧ p.tauIsR * x 3 + p.tauIaR * x 2 ≤ M :=
      ⟨add_nonneg (mul_nonneg p.htauIsR (hx 3).1) (mul_nonneg p.htauIaR (hx 2).1),
        (add_le_add (mul_le_mul_of_nonneg_left (hx 3).2 p.htauIsR)
          (mul_le_mul_of_nonneg_left (hx 2).2 p.htauIaR)).trans
          (by dsimp [M]; nlinarith [hIR, hZ, p.hN])⟩
    exact abs_sub_le_of_nonneg_le h1.1 h1.2 (ht _ p.htauRS hRS 5).1 (ht _ p.htauRS hRS 5).2
  · have h1 : 0 ≤ p.tauHD * x 4 + p.tauIsD * x 3 ∧ p.tauHD * x 4 + p.tauIsD * x 3 ≤ M :=
      ⟨add_nonneg (mul_nonneg p.htauHD (hx 4).1) (mul_nonneg p.htauIsD (hx 3).1),
        (add_le_add (mul_le_mul_of_nonneg_left (hx 4).2 p.htauHD)
          (mul_le_mul_of_nonneg_left (hx 3).2 p.htauIsD)).trans
          (by dsimp [M]; nlinarith [hHD_D, hZ, p.hN])⟩
    rw [abs_of_nonneg h1.1]; exact h1.2

theorem norm_covidControlCol_le_on_boxCube {p : CovidParams} {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N) (k : Fin 9) :
    ‖covidControlCol p x k‖ ≤ 3 * (covidZetaSum p + covidTauSum p) * p.N := by
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  obtain ⟨hEIa, hIaIs, hIaR, hIsR, hIsH, hIsD, hHR, hHD, hRS, hIa, hIs, _, _, hD_R, _⟩ :=
    covidTau_part_le p
  set M := (covidZetaSum p + covidTauSum p) * p.N
  have hM : 0 ≤ M := mul_nonneg (add_nonneg hZ hT) p.hN.le
  have hInf_nn : 0 ≤ covidForce p x * (x 0 / p.N) :=
    mul_nonneg (covidForce_nonneg p fun i ↦ (hx i).1) (div_nonneg (hx 0).1 p.hN.le)
  have hInf_le : covidForce p x * (x 0 / p.N) ≤ M :=
    (covidForce_mul_div_le_on_boxCube hx).trans (by dsimp [M]; nlinarith [hT, p.hN])
  have hInf_abs : |covidForce p x * (x 0 / p.N)| ≤ M := by
    rw [abs_of_nonneg hInf_nn]; exact hInf_le
  have hNegInf : |-covidForce p x * (x 0 / p.N)| ≤ M := by
    rw [show -covidForce p x * (x 0 / p.N) = -(covidForce p x * (x 0 / p.N)) by ring, abs_neg]
    exact hInf_abs
  have h0 : |(0 : ℝ)| ≤ M := by rw [abs_zero]; exact hM
  have ht_abs {c : ℝ} (hc : |c| ≤ covidTauSum p) (i : Fin 7) : |c * x i| ≤ M := by
    rw [abs_mul, abs_of_nonneg (hx i).1]
    exact (mul_le_mul hc (hx i).2 (hx i).1 hT).trans (by dsimp [M]; nlinarith [hZ, p.hN])
  have hcol2 : ‖covidControlCol p x 2‖ ≤ 3 * M := by
    refine norm_toLp7_le hM ?_ hNegInf h0 h0 h0 (ht_abs (by rwa [abs_of_nonneg p.htauRS]) 5) h0
    exact abs_sub_le_of_nonneg_le hInf_nn hInf_le (mul_nonneg p.htauRS (hx 5).1)
      ((mul_le_mul hRS (hx 5).2 (hx 5).1 hT).trans (by dsimp [M]; nlinarith [hZ, p.hN]))
  have hcol6 : ‖covidControlCol p x 6‖ ≤ 3 * M :=
    norm_toLp7_le hM h0 h0 h0 (ht_abs (by rwa [abs_of_nonneg (by positivity [p.htauIsR, p.htauIsH,
      p.htauIsD])]) 3) (ht_abs (by rw [abs_neg, abs_of_nonneg p.htauIsH]; exact hIsH) 3)
      (ht_abs (by rw [abs_neg, abs_of_nonneg p.htauIsR]; exact hIsR) 3)
      (ht_abs (by rw [abs_neg, abs_of_nonneg p.htauIsD]; exact hIsD) 3)
  rw [show 3 * (covidZetaSum p + covidTauSum p) * p.N = 3 * M by dsimp [M]; ring]
  fin_cases k
  · exact norm_toLp7_le hM hInf_abs hNegInf h0 h0 h0 h0 h0
  · exact norm_toLp7_le hM hNegInf hInf_abs h0 h0 h0 h0 h0
  · exact hcol2
  · exact hcol2
  · exact hcol2
  · refine norm_toLp7_le hM h0 (ht_abs (by rwa [abs_of_nonneg p.htauEIa]) 1) ?_
      (ht_abs (by rw [abs_neg, abs_of_nonneg p.htauIaIs]; exact hIaIs) 2) h0
      (ht_abs (by rw [abs_neg, abs_of_nonneg p.htauIaR]; exact hIaR) 2) h0
    rw [show -p.tauEIa * x 1 + (p.tauIaIs + p.tauIaR) * x 2 =
      (p.tauIaIs + p.tauIaR) * x 2 - p.tauEIa * x 1 by ring]
    exact abs_sub_le_of_nonneg_le (mul_nonneg (add_nonneg p.htauIaIs p.htauIaR) (hx 2).1)
      ((mul_le_mul hIa (hx 2).2 (hx 2).1 hT).trans (by dsimp [M]; nlinarith [hZ, p.hN]))
      (mul_nonneg p.htauEIa (hx 1).1)
      ((mul_le_mul hEIa (hx 1).2 (hx 1).1 hT).trans (by dsimp [M]; nlinarith [hZ, p.hN]))
  · exact hcol6
  · exact hcol6
  · exact norm_toLp7_le hM h0 h0 h0 h0 (ht_abs hD_R 4)
      (ht_abs (by rwa [abs_of_nonneg p.htauHR]) 4)
      (ht_abs (by rw [abs_neg, abs_of_nonneg p.htauHD]; exact hHD) 4)

/-- Linear control-norm bound on `covidControlMatrix` over `[0, p.N]^7`. -/
theorem norm_covidControlMatrix_le_linear {p : CovidParams} {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N) (u : Fin 9 → ℝ) :
    ‖covidControlMatrix p x u‖ ≤ covidControlOpBound p * ‖u‖ := by
  rw [covidControlMatrix_apply]
  calc ‖∑ k : Fin 9, u k • covidControlCol p x k‖
    _ ≤ ∑ k : Fin 9, ‖u k • covidControlCol p x k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 9, ‖u‖ * (3 * (covidZetaSum p + covidTauSum p) * p.N) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u k)
            (norm_covidControlCol_le_on_boxCube hx k) (norm_nonneg _) (norm_nonneg _)
    _ = covidControlOpBound p * ‖u‖ := by simp [covidControlOpBound]; ring

/-- Linear control-growth bound on `covidField` over the compartmental state box `[0, p.N]^7`. -/
theorem norm_covidField_le_linear {p : CovidParams} {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N) (u : Fin 9 → ℝ) :
    ‖covidField p x u‖ ≤ covidDriftBound p * p.N + covidControlOpBound p * ‖u‖ := by
  rw [covidField_eq_affine]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_covidDrift_le_linear hx) (norm_covidControlMatrix_le_linear hx u))

end JacobianAndBounds

/-! ### Adjoint operator coordinates, total linearization remainder, and measurability -/

section AdjointCoordinatesAndRemainder

private lemma adjoint_apply_eq_inner_single {i : Fin 7}
    (L : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7))
    (α : EuclideanSpace ℝ (Fin 7)) :
    L.adjoint α i = ⟪L (EuclideanSpace.single i (1 : ℝ)), α⟫ := by
  have hcoord : L.adjoint α i = ⟪EuclideanSpace.single i (1 : ℝ), L.adjoint α⟫ := by
    simp [EuclideanSpace.inner_single_left]
  rw [hcoord, ContinuousLinearMap.adjoint_inner_right]

private lemma neg_covidStateJacobian_adjoint_apply_aux (p : CovidParams)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) (i : Fin 7) :
    -(covidStateJacobian p x u).adjoint α i =
      ((let a := (1 - u 0 + u 1 - u 2 - u 3 - u 4) / p.N;
        ![(α 0 - α 1) * a * covidForce p x,
          (α 1 - α 2) * (1 - u 5) * p.tauEIa,
          (α 0 - α 1) * x 0 * a * p.zetaIaS +
            (1 - u 5) * ((α 2 - α 3) * p.tauIaIs + (α 2 - α 5) * p.tauIaR),
          (α 0 - α 1) * x 0 * a * p.zetaIsS + (1 - u 6 - u 7) *
            ((α 3 - α 5) * p.tauIsR + (α 3 - α 4) * p.tauIsH + (α 3 - α 6) * p.tauIsD),
          (α 0 - α 1) * x 0 * a * p.zetaHS +
            (1 - u 8) * (α 4 - α 6) * p.tauHD + u 8 * (α 4 - α 5) * p.tauHR,
          (α 5 - α 0) * (1 - u 2 - u 3 - u 4) * p.tauRS, 0]) i) := by
  fin_cases i <;>
    (change (-((covidStateJacobian p x u).adjoint α)) _ = _;
     rw [PiLp.neg_apply, adjoint_apply_eq_inner_single, PiLp.inner_apply, sum_fin7];
     simp only [RCLike.inner_apply, conj_trivial, covidStateJacobian_apply, covidForce_apply,
       EuclideanSpace.single, PiLp.single_apply, Fin.isValue];
     norm_num)
  all_goals ring

lemma neg_covidStateJacobian_adjoint_apply_0 (p : CovidParams) (x α : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : -(covidStateJacobian p x u).adjoint α 0 =
    (α 0 - α 1) / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x := by
  rw [neg_covidStateJacobian_adjoint_apply_aux]; dsimp; ring
lemma neg_covidStateJacobian_adjoint_apply_1 (p : CovidParams) (x α : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : -(covidStateJacobian p x u).adjoint α 1 =
    (α 1 - α 2) * (1 - u 5) * p.tauEIa := neg_covidStateJacobian_adjoint_apply_aux p x α u 1
lemma neg_covidStateJacobian_adjoint_apply_2 (p : CovidParams) (x α : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : -(covidStateJacobian p x u).adjoint α 2 =
    (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIaS +
      (1 - u 5) * ((α 2 - α 3) * p.tauIaIs + (α 2 - α 5) * p.tauIaR) := by
  rw [neg_covidStateJacobian_adjoint_apply_aux]; dsimp; ring
lemma neg_covidStateJacobian_adjoint_apply_3 (p : CovidParams) (x α : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : -(covidStateJacobian p x u).adjoint α 3 =
    (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIsS +
      (1 - u 6 - u 7) *
        ((α 3 - α 5) * p.tauIsR + (α 3 - α 4) * p.tauIsH + (α 3 - α 6) * p.tauIsD) := by
  rw [neg_covidStateJacobian_adjoint_apply_aux]; dsimp; ring
lemma neg_covidStateJacobian_adjoint_apply_4 (p : CovidParams) (x α : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : -(covidStateJacobian p x u).adjoint α 4 =
    (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaHS +
      (1 - u 8) * (α 4 - α 6) * p.tauHD + u 8 * (α 4 - α 5) * p.tauHR := by
  rw [neg_covidStateJacobian_adjoint_apply_aux]; dsimp; ring
lemma neg_covidStateJacobian_adjoint_apply_5 (p : CovidParams) (x α : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : -(covidStateJacobian p x u).adjoint α 5 =
    (α 5 - α 0) * (1 - u 2 - u 3 - u 4) * p.tauRS :=
  neg_covidStateJacobian_adjoint_apply_aux p x α u 5
lemma neg_covidStateJacobian_adjoint_apply_6 (p : CovidParams) (x α : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : -(covidStateJacobian p x u).adjoint α 6 = 0 :=
  neg_covidStateJacobian_adjoint_apply_aux p x α u 6

lemma inner_covidControlCol_0 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 0⟫ = (α 0 - α 1) * covidForce p x * (x 0 / p.N) := by
  rw [PiLp.inner_apply, sum_fin7]; simp only [RCLike.inner_apply, conj_trivial]
  change covidForce p x * (x 0 / p.N) * α 0 + (-covidForce p x * (x 0 / p.N)) * α 1 +
    0 * α 2 + 0 * α 3 + 0 * α 4 + 0 * α 5 + 0 * α 6 = _; ring
lemma inner_covidControlCol_1 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 1⟫ = (α 1 - α 0) * covidForce p x * (x 0 / p.N) := by
  rw [PiLp.inner_apply, sum_fin7]; simp only [RCLike.inner_apply, conj_trivial]
  change (-covidForce p x * (x 0 / p.N)) * α 0 + covidForce p x * (x 0 / p.N) * α 1 +
    0 * α 2 + 0 * α 3 + 0 * α 4 + 0 * α 5 + 0 * α 6 = _; ring
lemma inner_covidControlCol_2 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 2⟫ =
      (α 0 - α 1) * covidForce p x * (x 0 / p.N) + (α 5 - α 0) * p.tauRS * x 5 := by
  rw [PiLp.inner_apply, sum_fin7]; simp only [RCLike.inner_apply, conj_trivial]
  change (covidForce p x * (x 0 / p.N) - p.tauRS * x 5) * α 0 +
    (-covidForce p x * (x 0 / p.N)) * α 1 + 0 * α 2 + 0 * α 3 + 0 * α 4 +
    (p.tauRS * x 5) * α 5 + 0 * α 6 = _; ring
lemma inner_covidControlCol_3 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 3⟫ =
      (α 0 - α 1) * covidForce p x * (x 0 / p.N) + (α 5 - α 0) * p.tauRS * x 5 :=
  inner_covidControlCol_2 p α x
lemma inner_covidControlCol_4 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 4⟫ =
      (α 0 - α 1) * covidForce p x * (x 0 / p.N) + (α 5 - α 0) * p.tauRS * x 5 :=
  inner_covidControlCol_2 p α x
lemma inner_covidControlCol_5 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 5⟫ =
      (α 1 - α 2) * p.tauEIa * x 1 +
        ((α 2 - α 3) * p.tauIaIs + (α 2 - α 5) * p.tauIaR) * x 2 := by
  rw [PiLp.inner_apply, sum_fin7]; simp only [RCLike.inner_apply, conj_trivial]
  change 0 * α 0 + (p.tauEIa * x 1) * α 1 +
    (-p.tauEIa * x 1 + (p.tauIaIs + p.tauIaR) * x 2) * α 2 +
    (-p.tauIaIs * x 2) * α 3 + 0 * α 4 + (-p.tauIaR * x 2) * α 5 + 0 * α 6 = _; ring
lemma inner_covidControlCol_6 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 6⟫ =
      (α 3 * (p.tauIsR + p.tauIsH + p.tauIsD) -
        (α 4 * p.tauIsH + α 5 * p.tauIsR + α 6 * p.tauIsD)) * x 3 := by
  rw [PiLp.inner_apply, sum_fin7]; simp only [RCLike.inner_apply, conj_trivial]
  change 0 * α 0 + 0 * α 1 + 0 * α 2 + ((p.tauIsR + p.tauIsH + p.tauIsD) * x 3) * α 3 +
    (-p.tauIsH * x 3) * α 4 + (-p.tauIsR * x 3) * α 5 + (-p.tauIsD * x 3) * α 6 = _; ring
lemma inner_covidControlCol_7 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 7⟫ =
      (α 3 * (p.tauIsR + p.tauIsH + p.tauIsD) -
        (α 4 * p.tauIsH + α 5 * p.tauIsR + α 6 * p.tauIsD)) * x 3 :=
  inner_covidControlCol_6 p α x
lemma inner_covidControlCol_8 (p : CovidParams) (α x : EuclideanSpace ℝ (Fin 7)) :
    ⟪α, covidControlCol p x 8⟫ = ((α 5 - α 4) * p.tauHR + (α 4 - α 6) * p.tauHD) * x 4 := by
  rw [PiLp.inner_apply, sum_fin7]; simp only [RCLike.inner_apply, conj_trivial]
  change 0 * α 0 + 0 * α 1 + 0 * α 2 + 0 * α 3 +
    ((p.tauHD - p.tauHR) * x 4) * α 4 + (p.tauHR * x 4) * α 5 + (-p.tauHD * x 4) * α 6 = _; ring

/-- Total linearization remainder
`covidField p x₁ u₁ - covidField p x₀ u₀ - (D_x f(x₀, u₀)(x₁ - x₀) + f₂(x₀)(u₁ - u₀))`. -/
noncomputable def covidFieldRem (p : CovidParams) (x₀ x₁ : EuclideanSpace ℝ (Fin 7))
    (u₀ u₁ : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 7) :=
  covidField p x₁ u₁ - covidField p x₀ u₀ -
    (covidStateJacobian p x₀ u₀ (x₁ - x₀) + covidControlMatrix p x₀ (u₁ - u₀))

lemma covidStateJacobian_add_controlMatrix_add_covidFieldRem (p : CovidParams)
    (x₀ x₁ : EuclideanSpace ℝ (Fin 7)) (u₀ u₁ : Fin 9 → ℝ) :
    covidStateJacobian p x₀ u₀ (x₁ - x₀) +
        (covidControlMatrix p x₀ (u₁ - u₀) + covidFieldRem p x₀ x₁ u₀ u₁) =
      covidField p x₁ u₁ - covidField p x₀ u₀ := by
  dsimp only [covidFieldRem]; abel_nf

theorem covidFieldRem_eq (p : CovidParams) (x₀ x₁ : EuclideanSpace ℝ (Fin 7))
    (u₀ u₁ : Fin 9 → ℝ) :
    covidFieldRem p x₀ x₁ u₀ u₁ =
      covidQuadRem p x₀ x₁ u₀ +
        (covidControlMatrix p x₁ (u₁ - u₀) - covidControlMatrix p x₀ (u₁ - u₀)) := by
  have hdiff : covidField p x₁ u₁ - covidField p x₀ u₀ =
      (covidField p x₁ u₀ - covidField p x₀ u₀) + covidControlMatrix p x₁ (u₁ - u₀) := by
    rw [covidField_eq_affine p x₁ u₁, covidField_eq_affine p x₁ u₀,
      show u₁ = u₀ + (u₁ - u₀) by abel_nf, map_add]; abel_nf
  rw [covidFieldRem, hdiff, covidField_sub_eq_jacobian_add_quadRem]; abel_nf

private lemma abs_force_mul_div_sub_le {p : CovidParams} {x y : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.boxCube (Fin 7) 0 p.N) (hy : y ∈ ODE.boxCube (Fin 7) 0 p.N) :
    |covidForce p x * (x 0 / p.N) - covidForce p y * (y 0 / p.N)| ≤
      2 * covidZetaSum p * ‖x - y‖ := by
  have hcoord0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hx0_le : |x 0 / p.N| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (hx 0).1 p.hN.le), div_le_one p.hN]; exact (hx 0).2
  have hFy_le : |covidForce p y / p.N| ≤ covidZetaSum p := by
    rw [abs_of_nonneg (div_nonneg (covidForce_nonneg p fun i ↦ (hy i).1) p.hN.le), div_le_iff₀ p.hN]
    dsimp only [covidForce, covidZetaSum]
    nlinarith [p.hzetaIaS, p.hzetaIsS, p.hzetaHS, (hy 2).2, (hy 3).2, (hy 4).2]
  have hF_diff : |covidForce p x - covidForce p y| ≤ covidZetaSum p * ‖x - y‖ := by
    simpa only [show covidForce p x - covidForce p y = covidForce p (x - y) by
      simp [covidForce]; ring] using abs_covidForce_le p (x - y)
  rw [show covidForce p x * (x 0 / p.N) - covidForce p y * (y 0 / p.N) =
    (covidForce p x - covidForce p y) * (x 0 / p.N) + (covidForce p y / p.N) * (x 0 - y 0) by ring]
  have hZ := covidZetaSum_nonneg p
  calc |(covidForce p x - covidForce p y) * (x 0 / p.N) +
          (covidForce p y / p.N) * (x 0 - y 0)|
    _ ≤ |covidForce p x - covidForce p y| * |x 0 / p.N| +
          |covidForce p y / p.N| * |x 0 - y 0| := by
        simpa only [abs_mul] using
          abs_add_le ((covidForce p x - covidForce p y) * (x 0 / p.N))
            ((covidForce p y / p.N) * (x 0 - y 0))
    _ ≤ (covidZetaSum p * ‖x - y‖) * 1 + covidZetaSum p * ‖x - y‖ :=
        add_le_add (mul_le_mul hF_diff hx0_le (abs_nonneg _) (mul_nonneg hZ (norm_nonneg _)))
          (mul_le_mul hFy_le hcoord0 (abs_nonneg _) hZ)
    _ = 2 * covidZetaSum p * ‖x - y‖ := by ring

private lemma norm_covidControlCol_sub_le_on_boxCube {p : CovidParams}
    {x₀ x₁ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.boxCube (Fin 7) 0 p.N) (hx₁ : x₁ ∈ ODE.boxCube (Fin 7) 0 p.N) (k : Fin 9) :
    ‖covidControlCol p x₁ k - covidControlCol p x₀ k‖ ≤
      3 * (2 * covidZetaSum p + covidTauSum p) * ‖x₁ - x₀‖ := by
  set δ := ‖x₁ - x₀‖; set B := (2 * covidZetaSum p + covidTauSum p) * δ
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  obtain ⟨hEIa, hIaIs, hIaR, hIsR, hIsH, hIsD, _, hHD, hRS, _, _, _, _, hD_R, _⟩ :=
    covidTau_part_le p
  have hB : 0 ≤ B := mul_nonneg (by positivity) (norm_nonneg _)
  have hinf : |covidForce p x₁ * (x₁ 0 / p.N) - covidForce p x₀ * (x₀ 0 / p.N)| ≤
      2 * covidZetaSum p * δ := abs_force_mul_div_sub_le hx₁ hx₀
  have hcoord (i : Fin 7) : |x₁ i - x₀ i| ≤ δ := by
    simpa [δ, PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₀) i
  have htau {c : ℝ} (hc : |c| ≤ covidTauSum p) (j : Fin 7) : |c * x₁ j - c * x₀ j| ≤ B := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hc (hcoord j) (abs_nonneg _) hT).trans
      (by dsimp [B]; nlinarith [norm_nonneg (x₁ - x₀)])
  have h0 : |(0 : ℝ) - 0| ≤ B := by rw [sub_self, abs_zero]; exact hB
  have hInf : |covidForce p x₁ * (x₁ 0 / p.N) - covidForce p x₀ * (x₀ 0 / p.N)| ≤ B :=
    hinf.trans (by dsimp [B]; nlinarith [hT, norm_nonneg (x₁ - x₀)])
  have hNInf : |-covidForce p x₁ * (x₁ 0 / p.N) - -covidForce p x₀ * (x₀ 0 / p.N)| ≤ B := by
    rw [show -covidForce p x₁ * (x₁ 0 / p.N) - -covidForce p x₀ * (x₀ 0 / p.N) =
      -(covidForce p x₁ * (x₁ 0 / p.N) - covidForce p x₀ * (x₀ 0 / p.N)) by ring, abs_neg]
    exact hInf
  have hc2 : ‖covidControlCol p x₁ 2 - covidControlCol p x₀ 2‖ ≤ 3 * B := by
    unfold covidControlCol; rw [toLp7_sub]
    refine norm_toLp7_le hB ?_ hNInf h0 h0 h0 (htau (by rwa [abs_of_nonneg p.htauRS]) 5) h0
    rw [show covidForce p x₁ * (x₁ 0 / p.N) - p.tauRS * x₁ 5 -
        (covidForce p x₀ * (x₀ 0 / p.N) - p.tauRS * x₀ 5) =
      (covidForce p x₁ * (x₁ 0 / p.N) - covidForce p x₀ * (x₀ 0 / p.N)) -
        p.tauRS * (x₁ 5 - x₀ 5) by ring]
    have hRS' : |p.tauRS * (x₁ 5 - x₀ 5)| ≤ covidTauSum p * δ := by
      rw [abs_mul, abs_of_nonneg p.htauRS]
      exact mul_le_mul hRS (hcoord 5) (abs_nonneg _) hT
    exact (abs_sub _ _).trans ((add_le_add hinf hRS').trans
      (by dsimp [B]; nlinarith [hZ, hT, norm_nonneg (x₁ - x₀)]))
  have hc6 : ‖covidControlCol p x₁ 6 - covidControlCol p x₀ 6‖ ≤ 3 * B := by
    unfold covidControlCol; rw [toLp7_sub]
    exact norm_toLp7_le hB h0 h0 h0
      (htau (by rwa [abs_of_nonneg (by positivity [p.htauIsR, p.htauIsH, p.htauIsD])]) 3)
      (htau (by rw [abs_neg, abs_of_nonneg p.htauIsH]; exact hIsH) 3)
      (htau (by rw [abs_neg, abs_of_nonneg p.htauIsR]; exact hIsR) 3)
      (htau (by rw [abs_neg, abs_of_nonneg p.htauIsD]; exact hIsD) 3)
  rw [show 3 * (2 * covidZetaSum p + covidTauSum p) * δ = 3 * B by dsimp [B]; ring]
  fin_cases k
  · unfold covidControlCol; rw [toLp7_sub]; exact norm_toLp7_le hB hInf hNInf h0 h0 h0 h0 h0
  · unfold covidControlCol; rw [toLp7_sub]; exact norm_toLp7_le hB hNInf hInf h0 h0 h0 h0 h0
  · exact hc2
  · exact hc2
  · exact hc2
  · unfold covidControlCol; rw [toLp7_sub]
    refine norm_toLp7_le hB h0 (htau (by rwa [abs_of_nonneg p.htauEIa]) 1) ?_
      (htau (by rw [abs_neg, abs_of_nonneg p.htauIaIs]; exact hIaIs) 2) h0
      (htau (by rw [abs_neg, abs_of_nonneg p.htauIaR]; exact hIaR) 2) h0
    rw [show -p.tauEIa * x₁ 1 + (p.tauIaIs + p.tauIaR) * x₁ 2 -
        (-p.tauEIa * x₀ 1 + (p.tauIaIs + p.tauIaR) * x₀ 2) =
      (p.tauIaIs + p.tauIaR) * (x₁ 2 - x₀ 2) - p.tauEIa * (x₁ 1 - x₀ 1) by ring]
    have h1 : |(p.tauIaIs + p.tauIaR) * (x₁ 2 - x₀ 2)| ≤ (p.tauIaIs + p.tauIaR) * δ := by
      rw [abs_mul, abs_of_nonneg (add_nonneg p.htauIaIs p.htauIaR)]
      exact mul_le_mul_of_nonneg_left (hcoord 2) (add_nonneg p.htauIaIs p.htauIaR)
    have h2 : |p.tauEIa * (x₁ 1 - x₀ 1)| ≤ p.tauEIa * δ := by
      rw [abs_mul, abs_of_nonneg p.htauEIa]; exact mul_le_mul_of_nonneg_left (hcoord 1) p.htauEIa
    have h3 : (p.tauEIa + p.tauIaIs + p.tauIaR) * δ ≤ B := by
      dsimp [B, covidTauSum]
      nlinarith [hZ, p.htauIsR, p.htauIsH, p.htauIsD, p.htauHR, p.htauHD, p.htauRS,
        norm_nonneg (x₁ - x₀)]
    exact (abs_sub _ _).trans (by linarith)
  · exact hc6
  · exact hc6
  · unfold covidControlCol; rw [toLp7_sub]
    exact norm_toLp7_le hB h0 h0 h0 h0 (htau hD_R 4)
      (htau (by rwa [abs_of_nonneg p.htauHR]) 4)
      (htau (by rw [abs_neg, abs_of_nonneg p.htauHD]; exact hHD) 4)

/-- Explicit quadratic linearization remainder constant for `covidFieldRem` on
`ODE.boxCube (Fin 7) 0 p.N`. -/
noncomputable def covidRemConst (p : CovidParams) : ℝ :=
  max (2 * (1 + 5 * p.uMax) * (covidZetaSum p / p.N))
    (27 * (2 * covidZetaSum p + covidTauSum p))

lemma covidRemConst_nonneg (p : CovidParams) : 0 ≤ covidRemConst p := by
  have hZ := covidZetaSum_nonneg p; have hT := covidTauSum_nonneg p
  unfold covidRemConst; positivity [p.huMax0, p.hN]

theorem norm_covidFieldRem_le (p : CovidParams) {x₀ x₁ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.boxCube (Fin 7) 0 p.N) (hx₁ : x₁ ∈ ODE.boxCube (Fin 7) 0 p.N)
    {u₀ : Fin 9 → ℝ} (hu₀ : u₀ ∈ controlBox p.uMax) (u₁ : Fin 9 → ℝ) :
    ‖covidFieldRem p x₀ x₁ u₀ u₁‖ ≤
      covidRemConst p * (‖x₁ - x₀‖ ^ 2 + ‖x₁ - x₀‖ * ‖u₁ - u₀‖) := by
  rw [covidFieldRem_eq]
  have hq : ‖covidQuadRem p x₀ x₁ u₀‖ ≤ covidRemConst p * ‖x₁ - x₀‖ ^ 2 := by
    refine (norm_covidQuadRem_le p x₀ x₁ u₀).trans ?_
    have hu0 := norm_le_of_mem_controlBox p.huMax0 hu₀
    have hZN : 0 ≤ covidZetaSum p / p.N := div_nonneg (covidZetaSum_nonneg p) p.hN.le
    exact mul_le_mul_of_nonneg_right (le_trans (by gcongr) (le_max_left _ _)) (sq_nonneg _)
  have hcm : ‖covidControlMatrix p x₁ (u₁ - u₀) - covidControlMatrix p x₀ (u₁ - u₀)‖ ≤
      covidRemConst p * (‖x₁ - x₀‖ * ‖u₁ - u₀‖) := by
    rw [covidControlMatrix_apply, covidControlMatrix_apply, ← Finset.sum_sub_distrib]
    have hsum : ‖∑ k : Fin 9, (u₁ - u₀) k • (covidControlCol p x₁ k - covidControlCol p x₀ k)‖ ≤
        ∑ _k : Fin 9, ‖u₁ - u₀‖ * (3 * (2 * covidZetaSum p + covidTauSum p) * ‖x₁ - x₀‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₀) k)
          (norm_covidControlCol_sub_le_on_boxCube hx₀ hx₁ k) (norm_nonneg _) (norm_nonneg _))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hsum' : ‖∑ k : Fin 9, ((u₁ - u₀) k • covidControlCol p x₁ k -
        (u₁ - u₀) k • covidControlCol p x₀ k)‖ ≤
        (27 * (2 * covidZetaSum p + covidTauSum p)) * (‖x₁ - x₀‖ * ‖u₁ - u₀‖) := by
      simpa only [smul_sub] using hsum.trans_eq (by ring)
    exact hsum'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact ((norm_add_le _ _).trans (add_le_add hq hcm)).trans_eq (by ring)

theorem aestronglyMeasurable_covidStateJacobian_comp (p : CovidParams) {μ : Measure ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} {u : ℝ → (Fin 9 → ℝ)}
    (hx : AEStronglyMeasurable x μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ covidStateJacobian p (x t) (u t)) μ := by
  have hx0 : AEStronglyMeasurable (fun t ↦ x t 0) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) 0).continuous.comp_aestronglyMeasurable hx
  have hlam : AEStronglyMeasurable (fun t ↦ covidForce p (x t)) μ :=
    (continuous_covidForce p).comp_aestronglyMeasurable hx
  have hu' (k : Fin 9) : AEStronglyMeasurable (fun t ↦ u t k) μ :=
    (continuous_apply k).comp_aestronglyMeasurable hu
  have hc1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) μ := aestronglyMeasurable_const
  have hsub {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
      AEStronglyMeasurable (fun t ↦ f t - g t) μ := hf.sub hg
  have hadd {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
      AEStronglyMeasurable (fun t ↦ f t + g t) μ := hf.add hg
  have hmul {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
      AEStronglyMeasurable (fun t ↦ f t * g t) μ := hf.mul hg
  have hmc {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
      AEStronglyMeasurable (fun t ↦ f t * c) μ := hf.mul_const c
  have ha : AEStronglyMeasurable (fun t ↦ (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) / p.N) μ := by
    simpa only [div_eq_mul_inv] using
      hmc (hsub (hsub (hsub (hadd (hsub hc1 (hu' 0)) (hu' 1)) (hu' 2)) (hu' 3)) (hu' 4)) p.N⁻¹
  have hb2 : AEStronglyMeasurable (fun t ↦ (1 - u t 2 - u t 3 - u t 4) * p.tauRS) μ :=
    hmc (hsub (hsub (hsub hc1 (hu' 2)) (hu' 3)) (hu' 4)) p.tauRS
  have hb5 : AEStronglyMeasurable (fun t ↦ 1 - u t 5) μ := hsub hc1 (hu' 5)
  have hb6 : AEStronglyMeasurable (fun t ↦ 1 - u t 6 - u t 7) μ := hsub (hsub hc1 (hu' 6)) (hu' 7)
  have hb8 : AEStronglyMeasurable (fun t ↦ 1 - u t 8) μ := hsub hc1 (hu' 8)
  have hneg {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
      AEStronglyMeasurable (fun t ↦ -f t) μ := hf.neg
  have smul_bm (c : ℝ → ℝ) (hc : AEStronglyMeasurable c μ) (i j : Fin 7) :
      AEStronglyMeasurable (fun t ↦ c t • basisMat7 i j) μ :=
    hc.smul aestronglyMeasurable_const
  have bm_add {f g : ℝ → EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
      (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
      AEStronglyMeasurable (fun t ↦ f t + g t) μ := hf.add hg
  have bm_sub {f g : ℝ → EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
      (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
      AEStronglyMeasurable (fun t ↦ f t - g t) μ := hf.sub hg
  unfold covidStateJacobian
  exact bm_add (bm_add (bm_sub (bm_add (bm_add (bm_add (bm_sub (bm_add (bm_sub (bm_add (bm_sub
    (bm_add (bm_add (bm_add (bm_add (bm_sub (bm_add (bm_add (bm_sub (bm_sub (bm_sub
      (smul_bm _ (hneg (hmul ha hlam)) 0 0)
      (smul_bm _ (hmc (hmul ha hx0) p.zetaIaS) 0 2))
      (smul_bm _ (hmc (hmul ha hx0) p.zetaIsS) 0 3))
      (smul_bm _ (hmc (hmul ha hx0) p.zetaHS) 0 4))
      (smul_bm _ hb2 0 5))
      (smul_bm _ (hmul ha hlam) 1 0))
      (smul_bm _ (hmc hb5 p.tauEIa) 1 1))
      (smul_bm _ (hmc (hmul ha hx0) p.zetaIaS) 1 2))
      (smul_bm _ (hmc (hmul ha hx0) p.zetaIsS) 1 3))
      (smul_bm _ (hmc (hmul ha hx0) p.zetaHS) 1 4))
      (smul_bm _ (hmc hb5 p.tauEIa) 2 1))
      (smul_bm _ (hmc hb5 (p.tauIaIs + p.tauIaR)) 2 2))
      (smul_bm _ (hmc hb5 p.tauIaIs) 3 2))
      (smul_bm _ (hmc hb6 (p.tauIsR + p.tauIsH + p.tauIsD)) 3 3))
      (smul_bm _ (hmc hb6 p.tauIsH) 4 3))
      (smul_bm _ (hadd (hmc hb8 p.tauHD) (hmc (hu' 8) p.tauHR)) 4 4))
      (smul_bm _ (hmc hb5 p.tauIaR) 5 2))
      (smul_bm _ (hmc hb6 p.tauIsR) 5 3))
      (smul_bm _ (hmc (hu' 8) p.tauHR) 5 4))
      (smul_bm _ hb2 5 5))
      (smul_bm _ (hmc hb6 p.tauIsD) 6 3))
      (smul_bm _ (hmc hb8 p.tauHD) 6 4)

end AdjointCoordinatesAndRemainder

end Papers.arxiv_2505_18209
