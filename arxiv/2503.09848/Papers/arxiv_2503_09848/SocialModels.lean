module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, "A
   second-order numerical scheme for optimal control of non-linear Fokker-Planck equations and
   applications in social dynamics", arXiv:2503.09848, https://arxiv.org/abs/2503.09848.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2503_09848.ContinuumSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Steady States and Social Dynamics Models

Formalization of the five analytical and socio-economic test models studied in the numerical
experiments of Giacomo Albi and Elisa Calzola (`arXiv:2503.09848v2`), proved under standard Lean
axioms:

1. **One-dimensional opinion dynamics and analytical stationary state**:
   `opinion1DMean`, `opinion1DDiffusion`, `opinion1DNonlocalDrift`, `opinion1DStationaryDensity`,
   first-moment balance `opinion1D_nonlocal_first_moment_eq_zero`, conservation of the mean
   opinion `opinion1D_mean_conserved` under zero-flux boundary conditions, positivity, and the
   exact stationary zero-flux Fokker--Planck ODE `opinion1DStationaryDensity_zero_flux_ode`.
2. **Suboptimal control accuracy benchmark**:
   `suboptimalControlTest2`, `gaussianInitTest2`, terminal vanishing, positivity, and symmetry
   around `v = -1 / 2`.
3. **One-dimensional bounded-confidence consensus model**:
   `boundedConfidenceKernel1D`, `boundedConfidenceDiff1D`, `uniformDensity1D`, kernel symmetry,
   interior positivity of diffusion, and unit mass of the uniform initial density.
4. **Two-dimensional evolving opinions and social media contacts**:
   `socialContactsKernel1`, `socialContactsKernel2`, `socialContactsDrift2`,
   `socialContactsDiff`, `socialContactsInitDensity`, `penalizationLowContacts`,
   `penalizationHighContacts`, vanishing of the second adjoint nonlocal operator, log-normal
   drift equilibrium and mean reversion, and partition-of-unity properties of the contact-weighted
   penalizations.
5. **Two-dimensional bivariate opinion model**:
   `bivariateOpinionKernel`, `bivariateOpinionDiff`, `bivariatePolarizedInitDensity`, Euclidean
   bounded-confidence symmetry, interior positivity of the product diffusion, and antipodal
   symmetry of the polarized initial cluster density.
-/

public section

namespace Papers.arxiv_2503_09848

open MeasureTheory

/-! ### 1. One-Dimensional Opinion Dynamics and Analytical Stationary State -/

section Opinion1DSteadyState

/-- Mean opinion `m_v = ∫_{-1}^1 v f(v) dv` of a one-dimensional density `f` on `[-1, 1]`. -/
@[expose] noncomputable def opinion1DMean (f : ℝ → ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, v * f v

/-- Definitional expansion of `opinion1DMean`. -/
theorem opinion1DMean_def (f : ℝ → ℝ) :
    opinion1DMean f = ∫ v in (-1 : ℝ)..1, v * f v := rfl

/-- Degenerate Wright--Fisher-type diffusion `D(v) = (σ^2 / 2) (1 - v^2)^2` on `[-1, 1]`. -/
@[expose] noncomputable def opinion1DDiffusion (σ v : ℝ) : ℝ :=
  (σ ^ 2 / 2) * (1 - v ^ 2) ^ 2

/-- Definitional expansion of `opinion1DDiffusion`. -/
theorem opinion1DDiffusion_def (σ v : ℝ) :
    opinion1DDiffusion σ v = (σ ^ 2 / 2) * (1 - v ^ 2) ^ 2 := rfl

@[simp]
theorem opinion1DDiffusion_neg_one (σ : ℝ) : opinion1DDiffusion σ (-1) = 0 := by
  simp [opinion1DDiffusion_def]

@[simp]
theorem opinion1DDiffusion_one (σ : ℝ) : opinion1DDiffusion σ 1 = 0 := by
  simp [opinion1DDiffusion_def]

/-- Strict positivity of `opinion1DDiffusion σ v` on the open interval `(-1, 1)` for `σ ≠ 0`. -/
theorem opinion1DDiffusion_pos {σ v : ℝ} (hσ : σ ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) :
    0 < opinion1DDiffusion σ v := by
  rw [opinion1DDiffusion_def]
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hσ2 : 0 < σ ^ 2 / 2 := by positivity
  exact mul_pos hσ2 (pow_pos h1 2)

/-- Nonlocal alignment drift `P[f](v) = m_v - v` corresponding to constant interaction weight
`P(v, v*) = 1` on `[-1, 1]` for a unit-mass density. -/
@[expose] noncomputable def opinion1DNonlocalDrift (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  opinion1DMean f - v

/-- Definitional expansion of `opinion1DNonlocalDrift`. -/
theorem opinion1DNonlocalDrift_def (f : ℝ → ℝ) (v : ℝ) :
    opinion1DNonlocalDrift f v = opinion1DMean f - v := rfl

/-- For any unit-mass density `f` on `[-1, 1]`, the nonlocal interaction integral
`∫_{-1}^1 (v* - v) f(v*) dv*` coincides with `opinion1DNonlocalDrift f v = m_v - v`. -/
theorem opinion1D_integral_sub_mul_eq_nonlocalDrift {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1)
    (hvf : IntervalIntegrable (fun v ↦ v * f v) volume (-1) 1)
    (hmass : ∫ v in (-1 : ℝ)..1, f v = 1) (v : ℝ) :
    (∫ vStar in (-1 : ℝ)..1, (vStar - v) * f vStar) = opinion1DNonlocalDrift f v := by
  have heq : (fun vStar ↦ (vStar - v) * f vStar) = fun vStar ↦ vStar * f vStar - v * f vStar := by
    ext vStar; ring
  rw [heq, intervalIntegral.integral_sub hvf (hf.const_mul v), intervalIntegral.integral_const_mul,
    hmass, mul_one, opinion1DNonlocalDrift_def, opinion1DMean_def]

/-- **First-moment balance of the nonlocal drift**: for any unit-mass density `f` on `[-1, 1]`,
the spatial integral of the nonlocal drift flux `(m_v - v) f(v)` vanishes identically. -/
theorem opinion1D_nonlocal_first_moment_eq_zero {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1)
    (hvf : IntervalIntegrable (fun v ↦ v * f v) volume (-1) 1)
    (hmass : ∫ v in (-1 : ℝ)..1, f v = 1) :
    ∫ v in (-1 : ℝ)..1, (opinion1DMean f - v) * f v = 0 := by
  have heq : (fun v ↦ (opinion1DMean f - v) * f v) =
      fun v ↦ opinion1DMean f * f v - v * f v := by
    ext v; ring
  rw [heq, intervalIntegral.integral_sub (hf.const_mul (opinion1DMean f)) hvf,
    intervalIntegral.integral_const_mul, hmass, mul_one, opinion1DMean_def, sub_self]

/-- **Mean opinion conservation**: for any solution `f(v, t)` of the uncontrolled one-dimensional
Fokker--Planck equation `∂_t f = ∂_v (-(m_v(t) - v) f + ∂_v (D(v) f))` on `[-1, 1]` with unit
mass and zero-flux boundary conditions `F(-1, t) = F(1, t) = 0`, the time derivative of the mean
opinion `m_v(t) = ∫_{-1}^1 v f(v, t) dv` vanishes identically. -/
theorem opinion1D_mean_conserved {f dtf F dF : ℝ → ℝ → ℝ} {σ t : ℝ}
    (hf_int : IntervalIntegrable (fun v ↦ f v t) volume (-1) 1)
    (hvf_int : IntervalIntegrable (fun v ↦ v * f v t) volume (-1) 1)
    (hmass : ∫ v in (-1 : ℝ)..1, f v t = 1)
    (hF_eq : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
      F v t = -(opinion1DMean (fun x ↦ f x t) - v) * f v t +
        deriv (fun x ↦ opinion1DDiffusion σ x * f x t) v)
    (hDf_deriv : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x ↦ opinion1DDiffusion σ x * f x t)
        (deriv (fun x ↦ opinion1DDiffusion σ x * f x t) v) v)
    (hDf_int : IntervalIntegrable
      (fun v ↦ deriv (fun x ↦ opinion1DDiffusion σ x * f x t) v) volume (-1) 1)
    (hF_deriv : ∀ v ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x ↦ F x t) (dF v t) v)
    (hF_int : IntervalIntegrable (fun v ↦ dF v t) volume (-1) 1)
    (hbc : IsZeroFluxBoundary1D F (-1) 1 t)
    (hpde : ∀ v ∈ Set.uIcc (-1 : ℝ) 1, dtf v t = dF v t) :
    ∫ v in (-1 : ℝ)..1, v * dtf v t = 0 := by
  have hint_drift : IntervalIntegrable
      (fun v ↦ -(opinion1DMean (fun x ↦ f x t) - v) * f v t) volume (-1) 1 :=
    ((hf_int.const_mul _).sub hvf_int).neg.congr fun v _ ↦ by
      simp only [Pi.neg_apply]
      ring
  have hF_zero : ∫ v in (-1 : ℝ)..1, F v t = 0 := by
    rw [intervalIntegral.integral_congr hF_eq,
      intervalIntegral.integral_add hint_drift hDf_int]
    have h1 : (∫ v in (-1 : ℝ)..1, -(opinion1DMean (fun x ↦ f x t) - v) * f v t) = 0 := by
      have heq : (fun v ↦ -(opinion1DMean (fun x ↦ f x t) - v) * f v t) =
          fun v ↦ -((opinion1DMean (fun x ↦ f x t) - v) * f v t) := by
        ext v; ring
      rw [heq, intervalIntegral.integral_neg,
        opinion1D_nonlocal_first_moment_eq_zero hf_int hvf_int hmass, neg_zero]
    have h2 : (∫ v in (-1 : ℝ)..1, deriv (fun x ↦ opinion1DDiffusion σ x * f x t) v) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDf_deriv hDf_int]
      simp [opinion1DDiffusion_one, opinion1DDiffusion_neg_one]
    rw [h1, h2, add_zero]
  have hid_deriv : ∀ v ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x) 1 v :=
    fun v _ ↦ hasDerivAt_id v
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hid_deriv hF_deriv intervalIntegrable_const hF_int
  have hpde_mul : ∀ v ∈ Set.uIcc (-1 : ℝ) 1, v * dtf v t = v * dF v t :=
    fun v hv ↦ by rw [hpde v hv]
  rcases (isZeroFluxBoundary1D_iff F (-1) 1 t).mp hbc with ⟨hbc_left, hbc_right⟩
  rw [intervalIntegral.integral_congr hpde_mul, hibp, hbc_left, hbc_right]
  simp only [one_mul, mul_zero, sub_self, hF_zero]

/-- Analytical stationary probability density of the one-dimensional opinion Fokker--Planck
equation on `(-1, 1)` with conserved mean `m_bar` and diffusion parameter `σ`:
`f^∞(v) = K_∞ (1 + v)^{-2 + m_bar / (2 σ^2)} (1 - v)^{-2 - m_bar / (2 σ^2)}
exp(-(1 - m_bar v) / (σ^2 (1 - v^2)))`. -/
@[expose] noncomputable def opinion1DStationaryDensity (K_inf m_bar σ v : ℝ) : ℝ :=
  K_inf * (1 + v) ^ (-2 + m_bar / (2 * σ ^ 2)) * (1 - v) ^ (-2 - m_bar / (2 * σ ^ 2)) *
    Real.exp (-(1 - m_bar * v) / (σ ^ 2 * (1 - v ^ 2)))

/-- Definitional expansion of `opinion1DStationaryDensity`. -/
theorem opinion1DStationaryDensity_def (K_inf m_bar σ v : ℝ) :
    opinion1DStationaryDensity K_inf m_bar σ v =
      K_inf * (1 + v) ^ (-2 + m_bar / (2 * σ ^ 2)) * (1 - v) ^ (-2 - m_bar / (2 * σ ^ 2)) *
        Real.exp (-(1 - m_bar * v) / (σ ^ 2 * (1 - v ^ 2))) := rfl

/-- Strict positivity of `opinion1DStationaryDensity` on `(-1, 1)` for `K_∞ > 0`. -/
theorem opinion1DStationaryDensity_pos {K_inf m_bar σ v : ℝ}
    (hK : 0 < K_inf) (hv : v ∈ Set.Ioo (-1) 1) :
    0 < opinion1DStationaryDensity K_inf m_bar σ v := by
  rw [opinion1DStationaryDensity_def]
  have hp1 : 0 < 1 + v := by linarith [hv.1]
  have hm1 : 0 < 1 - v := by linarith [hv.2]
  exact mul_pos
    (mul_pos (mul_pos hK (Real.rpow_pos_of_pos hp1 _)) (Real.rpow_pos_of_pos hm1 _))
    (Real.exp_pos _)

private noncomputable def stationaryLogPotential (m_bar σ v : ℝ) : ℝ :=
  (m_bar / (2 * σ ^ 2)) * Real.log (1 + v) -
    (m_bar / (2 * σ ^ 2)) * Real.log (1 - v) -
    (1 - m_bar * v) / (σ ^ 2 * (1 - v ^ 2))

private lemma opinion1DDiffusion_mul_stationary_eq {K_inf m_bar σ v : ℝ}
    (hv : v ∈ Set.Ioo (-1) 1) :
    opinion1DDiffusion σ v * opinion1DStationaryDensity K_inf m_bar σ v =
      (K_inf * σ ^ 2 / 2) * Real.exp (stationaryLogPotential m_bar σ v) := by
  have hp1 : 0 < 1 + v := by linarith [hv.1]
  have hm1 : 0 < 1 - v := by linarith [hv.2]
  have hsq : (1 - v ^ 2) ^ 2 = (1 + v) ^ (2 : ℝ) * (1 - v) ^ (2 : ℝ) := by
    norm_cast
    ring
  have hrp1 : (1 + v) ^ (2 : ℝ) * (1 + v) ^ (-2 + m_bar / (2 * σ ^ 2)) =
      (1 + v) ^ (m_bar / (2 * σ ^ 2)) := by
    rw [← Real.rpow_add hp1]
    congr 1; ring
  have hrp2 : (1 - v) ^ (2 : ℝ) * (1 - v) ^ (-2 - m_bar / (2 * σ ^ 2)) =
      (1 - v) ^ (-m_bar / (2 * σ ^ 2)) := by
    rw [← Real.rpow_add hm1]
    congr 1; ring
  rw [opinion1DDiffusion_def, opinion1DStationaryDensity_def, hsq]
  calc (σ ^ 2 / 2) * ((1 + v) ^ (2 : ℝ) * (1 - v) ^ (2 : ℝ)) *
        (K_inf * (1 + v) ^ (-2 + m_bar / (2 * σ ^ 2)) * (1 - v) ^ (-2 - m_bar / (2 * σ ^ 2)) *
          Real.exp (-(1 - m_bar * v) / (σ ^ 2 * (1 - v ^ 2))))
      = (K_inf * σ ^ 2 / 2) *
          (((1 + v) ^ (2 : ℝ) * (1 + v) ^ (-2 + m_bar / (2 * σ ^ 2))) *
            ((1 - v) ^ (2 : ℝ) * (1 - v) ^ (-2 - m_bar / (2 * σ ^ 2)))) *
          Real.exp (-(1 - m_bar * v) / (σ ^ 2 * (1 - v ^ 2))) := by ring
    _ = (K_inf * σ ^ 2 / 2) *
          (Real.exp (Real.log (1 + v) * (m_bar / (2 * σ ^ 2))) *
            Real.exp (Real.log (1 - v) * (-m_bar / (2 * σ ^ 2)))) *
          Real.exp (-(1 - m_bar * v) / (σ ^ 2 * (1 - v ^ 2))) := by
        rw [hrp1, hrp2, Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hm1]
    _ = (K_inf * σ ^ 2 / 2) * Real.exp (stationaryLogPotential m_bar σ v) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        unfold stationaryLogPotential
        ring

private lemma hasDerivAt_stationaryLogPotential {m_bar σ v : ℝ}
    (hσ : σ ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) :
    HasDerivAt (stationaryLogPotential m_bar σ)
      ((m_bar - v) / opinion1DDiffusion σ v) v := by
  have hp1 : 0 < 1 + v := by linarith [hv.1]
  have hm1 : 0 < 1 - v := by linarith [hv.2]
  have h1v2 : 1 - v ^ 2 ≠ 0 := by nlinarith [hv.1, hv.2]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hd_p1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 v :=
    (hasDerivAt_id v).const_add (1 : ℝ)
  have hd_m1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := by
    refine ((hasDerivAt_id v).const_sub (1 : ℝ)).congr_deriv ?_
    ring
  have hd_log1 : HasDerivAt (fun x ↦ (m_bar / (2 * σ ^ 2)) * Real.log (1 + x))
      ((m_bar / (2 * σ ^ 2)) * (1 + v)⁻¹) v := by
    refine ((hd_p1.log hp1.ne').const_mul (m_bar / (2 * σ ^ 2))).congr_deriv ?_
    ring
  have hd_log2 : HasDerivAt (fun x ↦ (m_bar / (2 * σ ^ 2)) * Real.log (1 - x))
      ((m_bar / (2 * σ ^ 2)) * (-(1 - v)⁻¹)) v := by
    refine ((hd_m1.log hm1.ne').const_mul (m_bar / (2 * σ ^ 2))).congr_deriv ?_
    ring
  have hd_num : HasDerivAt (fun x : ℝ ↦ 1 - m_bar * x) (-m_bar) v := by
    have hmul : HasDerivAt (fun x : ℝ ↦ m_bar * x) m_bar v := by
      refine ((hasDerivAt_id v).const_mul m_bar).congr_deriv ?_
      ring
    refine (hmul.const_sub (1 : ℝ)).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun x : ℝ ↦ σ ^ 2 * (1 - x ^ 2)) (σ ^ 2 * (-(2 * v))) v := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by
      refine (hasDerivAt_pow 2 v).congr_deriv ?_
      ring
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * v)) v := by
      refine (hpow.const_sub (1 : ℝ)).congr_deriv ?_
      ring
    exact hsub.const_mul (σ ^ 2)
  have hd_quot := hd_num.div hd_den (mul_ne_zero hσ2 h1v2)
  have hcomb := (hd_log1.sub hd_log2).sub hd_quot
  refine hcomb.congr_deriv ?_
  rw [opinion1DDiffusion_def]
  have hp1_ne : 1 + v ≠ 0 := hp1.ne'
  have hm1_ne : 1 - v ≠ 0 := hm1.ne'
  field_simp [hσ2, h1v2, hp1_ne, hm1_ne]
  ring

/-- **Exact stationary Fokker--Planck ODE**: for every `K_∞ > 0`, `σ ≠ 0`, and `v ∈ (-1, 1)`,
`f^∞(v) = opinion1DStationaryDensity K_inf m_bar σ v` solves the zero-flux equilibrium ODE
`-(m_bar - v) f^∞(v) + ∂_v (D(v) f^∞(v)) = 0`. -/
theorem opinion1DStationaryDensity_zero_flux_ode {K_inf m_bar σ v : ℝ}
    (hσ : σ ≠ 0) (hv : v ∈ Set.Ioo (-1) 1) :
    -(m_bar - v) * opinion1DStationaryDensity K_inf m_bar σ v +
      deriv (fun x ↦ opinion1DDiffusion σ x *
        opinion1DStationaryDensity K_inf m_bar σ x) v = 0 := by
  have hev : (fun x ↦ opinion1DDiffusion σ x *
        opinion1DStationaryDensity K_inf m_bar σ x) =ᶠ[nhds v]
      fun x ↦ (K_inf * σ ^ 2 / 2) * Real.exp (stationaryLogPotential m_bar σ x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with x hx
    exact opinion1DDiffusion_mul_stationary_eq hx
  have hd_pot := hasDerivAt_stationaryLogPotential (m_bar := m_bar) hσ hv
  have hd_exp : HasDerivAt
      (fun x ↦ (K_inf * σ ^ 2 / 2) * Real.exp (stationaryLogPotential m_bar σ x))
      ((K_inf * σ ^ 2 / 2) *
        (Real.exp (stationaryLogPotential m_bar σ v) *
          ((m_bar - v) / opinion1DDiffusion σ v))) v :=
    (hd_pot.exp).const_mul (K_inf * σ ^ 2 / 2)
  have hderiv_eq :
      deriv (fun x ↦ opinion1DDiffusion σ x *
        opinion1DStationaryDensity K_inf m_bar σ x) v =
        (K_inf * σ ^ 2 / 2) *
          (Real.exp (stationaryLogPotential m_bar σ v) *
            ((m_bar - v) / opinion1DDiffusion σ v)) := by
    rw [hev.deriv_eq, hd_exp.deriv]
  have hD_ne : opinion1DDiffusion σ v ≠ 0 := (opinion1DDiffusion_pos hσ hv).ne'
  rw [hderiv_eq]
  have hprod := opinion1DDiffusion_mul_stationary_eq
    (K_inf := K_inf) (m_bar := m_bar) (σ := σ) hv
  calc -(m_bar - v) * opinion1DStationaryDensity K_inf m_bar σ v +
        (K_inf * σ ^ 2 / 2) *
          (Real.exp (stationaryLogPotential m_bar σ v) *
            ((m_bar - v) / opinion1DDiffusion σ v))
      = -(m_bar - v) * opinion1DStationaryDensity K_inf m_bar σ v +
          ((K_inf * σ ^ 2 / 2) * Real.exp (stationaryLogPotential m_bar σ v)) *
            ((m_bar - v) / opinion1DDiffusion σ v) := by ring
    _ = -(m_bar - v) * opinion1DStationaryDensity K_inf m_bar σ v +
          (opinion1DDiffusion σ v * opinion1DStationaryDensity K_inf m_bar σ v) *
            ((m_bar - v) / opinion1DDiffusion σ v) := by rw [← hprod]
    _ = 0 := by field_simp [hD_ne]; ring

end Opinion1DSteadyState

/-! ### 2. Suboptimal Control Accuracy Benchmark -/

section SuboptimalControlBenchmark

/-- Fixed suboptimal control `u(v, t) = (-(5 / 2) v + 1 / 2) (T - t)` used in the coupled
forward-backward convergence benchmark. -/
@[expose] noncomputable def suboptimalControlTest2 (T v t : ℝ) : ℝ :=
  (-(5 / 2 : ℝ) * v + 1 / 2) * (T - t)

/-- Definitional expansion of `suboptimalControlTest2`. -/
theorem suboptimalControlTest2_def (T v t : ℝ) :
    suboptimalControlTest2 T v t = (-(5 / 2 : ℝ) * v + 1 / 2) * (T - t) := rfl

/-- The suboptimal control vanishes at the terminal time `t = T`. -/
@[simp]
theorem suboptimalControlTest2_terminal (T v : ℝ) :
    suboptimalControlTest2 T v T = 0 := by
  simp [suboptimalControlTest2_def]

/-- Initial Gaussian density `f_0(v) = K_0 exp(-(v + 0.5)^2 / 0.5)` with mean `-0.5` and
variance `0.25`. -/
@[expose] noncomputable def gaussianInitTest2 (K₀ v : ℝ) : ℝ :=
  K₀ * Real.exp (-((v + 1 / 2) ^ 2 / (1 / 2)))

/-- Definitional expansion of `gaussianInitTest2`. -/
theorem gaussianInitTest2_def (K₀ v : ℝ) :
    gaussianInitTest2 K₀ v = K₀ * Real.exp (-((v + 1 / 2) ^ 2 / (1 / 2))) := rfl

/-- Strict positivity of `gaussianInitTest2` for `K_0 > 0`. -/
theorem gaussianInitTest2_pos {K₀ : ℝ} (hK : 0 < K₀) (v : ℝ) :
    0 < gaussianInitTest2 K₀ v := by
  rw [gaussianInitTest2_def]
  exact mul_pos hK (Real.exp_pos _)

/-- Reflection symmetry of `gaussianInitTest2` around the mean `v = -1 / 2`:
`f_0(-1 - v) = f_0(v)`. -/
theorem gaussianInitTest2_symm (K₀ v : ℝ) :
    gaussianInitTest2 K₀ (-1 - v) = gaussianInitTest2 K₀ v := by
  simp only [gaussianInitTest2_def]
  congr 2
  ring

end SuboptimalControlBenchmark

/-! ### 3. One-Dimensional Bounded-Confidence Consensus Model -/

section BoundedConfidence1D

/-- Bounded-confidence Hegselmann--Krause interaction kernel `P(v, v*) = 1_{|v - v*| ≤ 0.1}`. -/
@[expose] noncomputable def boundedConfidenceKernel1D (v v' : ℝ) : ℝ :=
  if |v - v'| ≤ (1 / 10 : ℝ) then (1 : ℝ) else 0

/-- Definitional expansion of `boundedConfidenceKernel1D`. -/
theorem boundedConfidenceKernel1D_def (v v' : ℝ) :
    boundedConfidenceKernel1D v v' = if |v - v'| ≤ (1 / 10 : ℝ) then (1 : ℝ) else 0 := rfl

/-- Symmetry `P(v, v*) = P(v*, v)` of the bounded-confidence kernel. -/
theorem boundedConfidenceKernel1D_symm (v v' : ℝ) :
    boundedConfidenceKernel1D v v' = boundedConfidenceKernel1D v' v := by
  simp only [boundedConfidenceKernel1D_def, abs_sub_comm]

/-- Nonnegativity of `boundedConfidenceKernel1D`. -/
theorem boundedConfidenceKernel1D_nonneg (v v' : ℝ) :
    0 ≤ boundedConfidenceKernel1D v v' := by
  rw [boundedConfidenceKernel1D_def]
  split_ifs <;> norm_num

/-- Diffusion coefficient `D(v) = 5 × 10^{-3} (1 - v^2)` on `[-1, 1]`. -/
@[expose] noncomputable def boundedConfidenceDiff1D (v : ℝ) : ℝ :=
  (5e-3 : ℝ) * (1 - v ^ 2)

/-- Definitional expansion of `boundedConfidenceDiff1D`. -/
theorem boundedConfidenceDiff1D_def (v : ℝ) :
    boundedConfidenceDiff1D v = (5e-3 : ℝ) * (1 - v ^ 2) := rfl

/-- Strict positivity of `boundedConfidenceDiff1D` on `(-1, 1)`. -/
theorem boundedConfidenceDiff1D_pos {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    0 < boundedConfidenceDiff1D v := by
  rw [boundedConfidenceDiff1D_def]
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  linarith

/-- Uniform initial probability density `f_0(v) = 1 / 2` on `[-1, 1]`. -/
@[expose] noncomputable def uniformDensity1D (_ : ℝ) : ℝ :=
  (1 / 2 : ℝ)

/-- Definitional expansion of `uniformDensity1D`. -/
theorem uniformDensity1D_def (v : ℝ) :
    uniformDensity1D v = (1 / 2 : ℝ) := rfl

/-- The uniform density `uniformDensity1D` integrates to `1` over `[-1, 1]`. -/
theorem intervalIntegral_uniformDensity1D :
    ∫ v in (-1 : ℝ)..1, uniformDensity1D v = 1 := by
  simp only [uniformDensity1D_def, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

end BoundedConfidence1D

/-! ### 4. Two-Dimensional Evolving Opinions and Social Media Contacts -/

section OpinionAndContacts2D

/-- Contact-weighted opinion interaction kernel
`P_1(v_1, v_2, v_1*, v_2*) = 1_{|v_1 - v_1*| ≤ Δ v_2* / (v_2 + v_2*)} (v_2* / (v_2 + v_2*))`. -/
@[expose] noncomputable def socialContactsKernel1 (Δ v₁ v₂ v₁' v₂' : ℝ) : ℝ :=
  if |v₁ - v₁'| ≤ Δ * (v₂' / (v₂ + v₂')) then v₂' / (v₂ + v₂') else 0

/-- Definitional expansion of `socialContactsKernel1`. -/
theorem socialContactsKernel1_def (Δ v₁ v₂ v₁' v₂' : ℝ) :
    socialContactsKernel1 Δ v₁ v₂ v₁' v₂' =
      if |v₁ - v₁'| ≤ Δ * (v₂' / (v₂ + v₂')) then v₂' / (v₂ + v₂') else 0 := rfl

/-- Zero interaction kernel `P_2 ≡ 0` in the social-contacts coordinate. -/
@[expose] def socialContactsKernel2 (_ _ _ _ : ℝ) : ℝ :=
  (0 : ℝ)

/-- Definitional expansion of `socialContactsKernel2`. -/
theorem socialContactsKernel2_def (v₁ v₂ v₁' v₂' : ℝ) :
    socialContactsKernel2 v₁ v₂ v₁' v₂' = 0 := rfl

/-- Because `P_2 ≡ 0`, the second adjoint nonlocal interaction operator `Q_2[f, ψ]` vanishes
identically. -/
theorem socialContacts_adjointOp2_eq_zero (Ω : Set (Fin 2 → ℝ))
    (P₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (f : (Fin 2 → ℝ) → ℝ → ℝ) (dpsi : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ)
    (v : Fin 2 → ℝ) (t : ℝ) :
    adjointNonlocalOp Ω
      (Fin.cases P₁ (fun _ vStar w ↦ socialContactsKernel2 (vStar 0) (vStar 1) (w 0) (w 1)))
      f dpsi 1 v t = 0 := by
  change ∫ vStar in Ω,
    socialContactsKernel2 (vStar 0) (vStar 1) (v 0) (v 1) * (v 1 - vStar 1) *
      f vStar t * dpsi 1 vStar t = 0
  simp [socialContactsKernel2_def]

/-- Log-normal restoring drift `h_2(v_1, v_2) = (μ / 2) log(v_2 / v̂_2) v_2` in the contacts
variable. -/
@[expose] noncomputable def socialContactsDrift2 (μ v₂_hat v₂ : ℝ) : ℝ :=
  (μ / 2) * Real.log (v₂ / v₂_hat) * v₂

/-- Definitional expansion of `socialContactsDrift2`. -/
theorem socialContactsDrift2_def (μ v₂_hat v₂ : ℝ) :
    socialContactsDrift2 μ v₂_hat v₂ = (μ / 2) * Real.log (v₂ / v₂_hat) * v₂ := rfl

/-- Equilibrium of the log-normal contacts drift at `v_2 = v̂_2 ≠ 0`. -/
theorem socialContactsDrift2_eq_zero_at_hat {μ v₂_hat : ℝ} (hv₂_hat : v₂_hat ≠ 0) :
    socialContactsDrift2 μ v₂_hat v₂_hat = 0 := by
  simp [socialContactsDrift2_def, div_self hv₂_hat]

/-- Below the target contact level `0 < v_2 < v̂_2`, `h_2(v_1, v_2) < 0` (driving `-h_2 > 0`
upward toward `v̂_2`). -/
theorem socialContactsDrift2_neg_of_lt {μ v₂_hat v₂ : ℝ}
    (hμ : 0 < μ) (hv₂ : 0 < v₂) (hlt : v₂ < v₂_hat) :
    socialContactsDrift2 μ v₂_hat v₂ < 0 := by
  rw [socialContactsDrift2_def]
  have hv₂_hat : 0 < v₂_hat := hv₂.trans hlt
  have hlog : Real.log (v₂ / v₂_hat) < 0 :=
    Real.log_neg (div_pos hv₂ hv₂_hat) ((div_lt_one hv₂_hat).mpr hlt)
  have hμ2 : 0 < μ / 2 := by positivity
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ2 hlog) hv₂

/-- Above the target contact level `0 < v̂_2 < v_2`, `h_2(v_1, v_2) > 0` (driving `-h_2 < 0`
downward toward `v̂_2`). -/
theorem socialContactsDrift2_pos_of_gt {μ v₂_hat v₂ : ℝ}
    (hμ : 0 < μ) (hv₂_hat : 0 < v₂_hat) (hgt : v₂_hat < v₂) :
    0 < socialContactsDrift2 μ v₂_hat v₂ := by
  rw [socialContactsDrift2_def]
  have hv₂ : 0 < v₂ := hv₂_hat.trans hgt
  have hlog : 0 < Real.log (v₂ / v₂_hat) :=
    Real.log_pos ((one_lt_div hv₂_hat).mpr hgt)
  have hμ2 : 0 < μ / 2 := by positivity
  exact mul_pos (mul_pos hμ2 hlog) hv₂

/-- Diagonal diffusion coefficients `((σ^2 / 2)(1 - v_1^2), (ν^2 / 2) v_2^2)` for the
opinion-contacts model. -/
@[expose] noncomputable def socialContactsDiff (σ ν v₁ v₂ : ℝ) : ℝ × ℝ :=
  ((σ ^ 2 / 2) * (1 - v₁ ^ 2), (ν ^ 2 / 2) * v₂ ^ 2)

/-- Definitional expansion of `socialContactsDiff`. -/
theorem socialContactsDiff_def (σ ν v₁ v₂ : ℝ) :
    socialContactsDiff σ ν v₁ v₂ = ((σ ^ 2 / 2) * (1 - v₁ ^ 2), (ν ^ 2 / 2) * v₂ ^ 2) := rfl

/-- Three-cluster bivariate Gaussian initial density `f_0(v_1, v_2)` for the opinion-contacts
experiment. -/
@[expose] noncomputable def socialContactsInitDensity (K₀ v₁ v₂ : ℝ) : ℝ :=
  K₀ *
    (Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
      ((v₁ + 1 / 2) ^ 2 / (1 / 100) +
        ((v₁ + 1 / 2) / (1 / 10)) * ((v₂ - 10) / 5) +
        (v₂ - 10) ^ 2 / 25)) +
     Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
      ((v₁ - 3 / 4) ^ 2 / (1 / 100) -
        ((v₁ - 3 / 4) / (1 / 10)) * ((v₂ - 50) / 5) +
        (v₂ - 50) ^ 2 / 25)) +
     Real.exp (-(1 / (2 * (1 - (3 / 4 : ℝ) ^ 2))) *
      ((v₁ + 3 / 4) ^ 2 / (1 / 100) -
        (3 / 2) * ((v₁ + 3 / 4) / (1 / 10)) * ((v₂ - 50) / 5) +
        (v₂ - 50) ^ 2 / 25)))

/-- Definitional expansion of `socialContactsInitDensity`. -/
theorem socialContactsInitDensity_def (K₀ v₁ v₂ : ℝ) :
    socialContactsInitDensity K₀ v₁ v₂ =
      K₀ *
        (Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
          ((v₁ + 1 / 2) ^ 2 / (1 / 100) +
            ((v₁ + 1 / 2) / (1 / 10)) * ((v₂ - 10) / 5) +
            (v₂ - 10) ^ 2 / 25)) +
         Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
          ((v₁ - 3 / 4) ^ 2 / (1 / 100) -
            ((v₁ - 3 / 4) / (1 / 10)) * ((v₂ - 50) / 5) +
            (v₂ - 50) ^ 2 / 25)) +
         Real.exp (-(1 / (2 * (1 - (3 / 4 : ℝ) ^ 2))) *
          ((v₁ + 3 / 4) ^ 2 / (1 / 100) -
            (3 / 2) * ((v₁ + 3 / 4) / (1 / 10)) * ((v₂ - 50) / 5) +
            (v₂ - 50) ^ 2 / 25))) := rfl

/-- Strict positivity of `socialContactsInitDensity` for `K_0 > 0`. -/
theorem socialContactsInitDensity_pos {K₀ : ℝ} (hK : 0 < K₀) (v₁ v₂ : ℝ) :
    0 < socialContactsInitDensity K₀ v₁ v₂ := by
  rw [socialContactsInitDensity_def]
  exact mul_pos hK (add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _))

/-- Contact-dependent penalization weight `s_1(v_1, v_2) = (1 + exp(-(1 / 2)(v̂_2 - v_2)))^{-1}`
targeting low-contact agents (`v_2 < v̂_2`). -/
@[expose] noncomputable def penalizationLowContacts (v₂_hat v₂ : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(1 / 2 : ℝ) * (v₂_hat - v₂)))

/-- Definitional expansion of `penalizationLowContacts`. -/
theorem penalizationLowContacts_def (v₂_hat v₂ : ℝ) :
    penalizationLowContacts v₂_hat v₂ =
      1 / (1 + Real.exp (-(1 / 2 : ℝ) * (v₂_hat - v₂))) := rfl

/-- Contact-dependent penalization weight `s_1(v_1, v_2) = (1 + exp(-(1 / 2)(v_2 - v̂_2)))^{-1}`
targeting high-contact influencers (`v_2 > v̂_2`). -/
@[expose] noncomputable def penalizationHighContacts (v₂_hat v₂ : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(1 / 2 : ℝ) * (v₂ - v₂_hat)))

/-- Definitional expansion of `penalizationHighContacts`. -/
theorem penalizationHighContacts_def (v₂_hat v₂ : ℝ) :
    penalizationHighContacts v₂_hat v₂ =
      1 / (1 + Real.exp (-(1 / 2 : ℝ) * (v₂ - v₂_hat))) := rfl

/-- The low-contact and high-contact logistic penalizations form a partition of unity. -/
theorem penalization_sum_eq_one (v₂_hat v₂ : ℝ) :
    penalizationLowContacts v₂_hat v₂ + penalizationHighContacts v₂_hat v₂ = 1 := by
  rw [penalizationLowContacts_def, penalizationHighContacts_def]
  have hexp : -(1 / 2 : ℝ) * (v₂ - v₂_hat) = -(-(1 / 2 : ℝ) * (v₂_hat - v₂)) := by ring
  rw [hexp, Real.exp_neg]
  set e := Real.exp (-(1 / 2 : ℝ) * (v₂_hat - v₂))
  have he : e ≠ 0 := Real.exp_ne_zero _
  have h1 : 1 + e ≠ 0 := by positivity
  have hterm : 1 / (1 + e⁻¹) = e / (1 + e) := by
    rw [← mul_div_mul_left 1 (1 + e⁻¹) he, mul_one, mul_add, mul_inv_cancel₀ he, add_comm, mul_one]
  rw [hterm, ← add_div, div_self h1]

/-- `penalizationLowContacts` lies strictly in `(0, 1)`. -/
theorem penalizationLowContacts_mem_Ioo (v₂_hat v₂ : ℝ) :
    penalizationLowContacts v₂_hat v₂ ∈ Set.Ioo 0 1 := by
  rw [penalizationLowContacts_def]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(1 / 2 : ℝ) * (v₂_hat - v₂))]

/-- `penalizationHighContacts` lies strictly in `(0, 1)`. -/
theorem penalizationHighContacts_mem_Ioo (v₂_hat v₂ : ℝ) :
    penalizationHighContacts v₂_hat v₂ ∈ Set.Ioo 0 1 := by
  rw [penalizationHighContacts_def]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(1 / 2 : ℝ) * (v₂ - v₂_hat))]

/-- Both logistic penalizations equal `1 / 2` at the threshold `v_2 = v̂_2`. -/
theorem penalization_eq_half_at_hat (v₂_hat : ℝ) :
    penalizationLowContacts v₂_hat v₂_hat = 1 / 2 ∧
      penalizationHighContacts v₂_hat v₂_hat = 1 / 2 := by
  simp [penalizationLowContacts_def, penalizationHighContacts_def]
  norm_num

/-- Below the threshold `v_2 < v̂_2`, `penalizationLowContacts` strictly exceeds
`penalizationHighContacts`. -/
theorem penalizationLowContacts_gt_high_of_lt {v₂_hat v₂ : ℝ} (hlt : v₂ < v₂_hat) :
    penalizationHighContacts v₂_hat v₂ < penalizationLowContacts v₂_hat v₂ := by
  rw [penalizationLowContacts_def, penalizationHighContacts_def]
  apply one_div_lt_one_div_of_lt (by positivity)
  have hexp : Real.exp (-(1 / 2 : ℝ) * (v₂_hat - v₂)) <
      Real.exp (-(1 / 2 : ℝ) * (v₂ - v₂_hat)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Above the threshold `v̂_2 < v_2`, `penalizationHighContacts` strictly exceeds
`penalizationLowContacts`. -/
theorem penalizationHighContacts_gt_low_of_gt {v₂_hat v₂ : ℝ} (hgt : v₂_hat < v₂) :
    penalizationLowContacts v₂_hat v₂ < penalizationHighContacts v₂_hat v₂ := by
  rw [penalizationLowContacts_def, penalizationHighContacts_def]
  apply one_div_lt_one_div_of_lt (by positivity)
  have hexp : Real.exp (-(1 / 2 : ℝ) * (v₂ - v₂_hat)) <
      Real.exp (-(1 / 2 : ℝ) * (v₂_hat - v₂)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

end OpinionAndContacts2D

/-! ### 5. Two-Dimensional Bivariate Opinion Model -/

section BivariateOpinion2D

/-- Isotropic Euclidean bounded-confidence kernel
`P_1(v_1, v_2, v_1*, v_2*) = P_2(v_1, v_2, v_1*, v_2*) =
1_{√((v_1 - v_1*)^2 + (v_2 - v_2*)^2) ≤ Δ}`. -/
@[expose] noncomputable def bivariateOpinionKernel (Δ v₁ v₂ v₁' v₂' : ℝ) : ℝ :=
  if Real.sqrt ((v₁ - v₁') ^ 2 + (v₂ - v₂') ^ 2) ≤ Δ then (1 : ℝ) else 0

/-- Definitional expansion of `bivariateOpinionKernel`. -/
theorem bivariateOpinionKernel_def (Δ v₁ v₂ v₁' v₂' : ℝ) :
    bivariateOpinionKernel Δ v₁ v₂ v₁' v₂' =
      if Real.sqrt ((v₁ - v₁') ^ 2 + (v₂ - v₂') ^ 2) ≤ Δ then (1 : ℝ) else 0 := rfl

/-- Pairwise symmetry of the Euclidean bounded-confidence kernel. -/
theorem bivariateOpinionKernel_symm (Δ v₁ v₂ v₁' v₂' : ℝ) :
    bivariateOpinionKernel Δ v₁ v₂ v₁' v₂' = bivariateOpinionKernel Δ v₁' v₂' v₁ v₂ := by
  simp only [bivariateOpinionKernel_def]
  have h : (v₁ - v₁') ^ 2 + (v₂ - v₂') ^ 2 = (v₁' - v₁) ^ 2 + (v₂' - v₂) ^ 2 := by ring
  rw [h]

/-- Product Wright--Fisher diffusion coefficients
`((σ^2 / 2)(1 - v_1^2)(1 - v_2^2), (ν^2 / 2)(1 - v_1^2)(1 - v_2^2))` on `[-1, 1]^2`. -/
@[expose] noncomputable def bivariateOpinionDiff (σ ν v₁ v₂ : ℝ) : ℝ × ℝ :=
  ((σ ^ 2 / 2) * (1 - v₁ ^ 2) * (1 - v₂ ^ 2), (ν ^ 2 / 2) * (1 - v₁ ^ 2) * (1 - v₂ ^ 2))

/-- Definitional expansion of `bivariateOpinionDiff`. -/
theorem bivariateOpinionDiff_def (σ ν v₁ v₂ : ℝ) :
    bivariateOpinionDiff σ ν v₁ v₂ =
      ((σ ^ 2 / 2) * (1 - v₁ ^ 2) * (1 - v₂ ^ 2),
        (ν ^ 2 / 2) * (1 - v₁ ^ 2) * (1 - v₂ ^ 2)) := rfl

/-- Strict positivity of both components of `bivariateOpinionDiff` on `(-1, 1) × (-1, 1)` for
nonzero `σ, ν`. -/
theorem bivariateOpinionDiff_pos {σ ν v₁ v₂ : ℝ}
    (hσ : σ ≠ 0) (hν : ν ≠ 0) (hv₁ : v₁ ∈ Set.Ioo (-1) 1) (hv₂ : v₂ ∈ Set.Ioo (-1) 1) :
    0 < (bivariateOpinionDiff σ ν v₁ v₂).1 ∧ 0 < (bivariateOpinionDiff σ ν v₁ v₂).2 := by
  rw [bivariateOpinionDiff_def]
  have h1 : 0 < 1 - v₁ ^ 2 := by nlinarith [hv₁.1, hv₁.2]
  have h2 : 0 < 1 - v₂ ^ 2 := by nlinarith [hv₂.1, hv₂.2]
  have hσ2 : 0 < σ ^ 2 / 2 := by positivity
  have hν2 : 0 < ν ^ 2 / 2 := by positivity
  exact ⟨mul_pos (mul_pos hσ2 h1) h2, mul_pos (mul_pos hν2 h1) h2⟩

/-- Symmetric two-cluster polarized initial density `f_0(v_1, v_2)` centered at `(-0.5, 0.5)`
and `(0.5, -0.5)`. -/
@[expose] noncomputable def bivariatePolarizedInitDensity (v₁ v₂ : ℝ) : ℝ :=
  Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
    ((v₁ + 1 / 2) ^ 2 / (1 / 100) +
      ((v₁ + 1 / 2) / (1 / 10)) * ((v₂ - 1 / 2) / (1 / 10)) +
      (v₂ - 1 / 2) ^ 2 / (1 / 100))) +
  Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
    ((v₁ - 1 / 2) ^ 2 / (1 / 100) +
      ((v₁ - 1 / 2) / (1 / 10)) * ((v₂ + 1 / 2) / (1 / 10)) +
      (v₂ + 1 / 2) ^ 2 / (1 / 100)))

/-- Definitional expansion of `bivariatePolarizedInitDensity`. -/
theorem bivariatePolarizedInitDensity_def (v₁ v₂ : ℝ) :
    bivariatePolarizedInitDensity v₁ v₂ =
      Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
        ((v₁ + 1 / 2) ^ 2 / (1 / 100) +
          ((v₁ + 1 / 2) / (1 / 10)) * ((v₂ - 1 / 2) / (1 / 10)) +
          (v₂ - 1 / 2) ^ 2 / (1 / 100))) +
      Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
        ((v₁ - 1 / 2) ^ 2 / (1 / 100) +
          ((v₁ - 1 / 2) / (1 / 10)) * ((v₂ + 1 / 2) / (1 / 10)) +
          (v₂ + 1 / 2) ^ 2 / (1 / 100))) := rfl

/-- Strict positivity of `bivariatePolarizedInitDensity`. -/
theorem bivariatePolarizedInitDensity_pos (v₁ v₂ : ℝ) :
    0 < bivariatePolarizedInitDensity v₁ v₂ := by
  rw [bivariatePolarizedInitDensity_def]
  exact add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Antipodal symmetry `f_0(-v_1, -v_2) = f_0(v_1, v_2)` exchanging the two polarized opinion
clusters. -/
theorem bivariatePolarizedInitDensity_antipodal (v₁ v₂ : ℝ) :
    bivariatePolarizedInitDensity (-v₁) (-v₂) = bivariatePolarizedInitDensity v₁ v₂ := by
  simp only [bivariatePolarizedInitDensity_def]
  rw [add_comm]
  congr 1
  · congr 1; ring
  · congr 1; ring

end BivariateOpinion2D

end Papers.arxiv_2503_09848
