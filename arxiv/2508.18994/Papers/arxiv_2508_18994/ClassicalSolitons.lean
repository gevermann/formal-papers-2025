module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriya Chatterjee, Pranab Sarkar, Benoy
   Talukdar, "Travelling-wave solutions and solitons of KdV, mKdV and NLS equations",
   arXiv:2508.18994 (v1), https://arxiv.org/abs/2508.18994v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18994.Equations
public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Classical Solitons of KdV, mKdV, and Sine-Gordon Equations

Formalizes Section 2 of `arXiv:2508.18994v1`: the hyperbolic-secant bell soliton of the KdV
equation (bridged to `TauCeti.kdvSoliton`), the exponential/hyperbolic travelling-wave and `sech`
soliton of the mKdV equation, and the kink and anti-kink topological solitons of the sine-Gordon
equation.

## Main declarations

* `Papers.arxiv_2508_18994.kdvBellProfile`, `kdvBellProfile_zero`,
  `kdvBellProfile_first_integral_artanh`, `kdvBellProfile_first_integral_artanh_nonpos`,
  `kdvBellProfile_satisfies_secondOrderODE`, `travellingWave_kdvBellProfile_eq_kdvSoliton`,
  `kdvBellSoliton_isKdVSolution`, `tendsto_kdvBellProfile_atTop`, `tendsto_kdvBellProfile_atBot`:
  the KdV bell soliton `f(ξ) = (c / 2) sech^2((√c / 2) ξ)` (Eqs. 11–13).
* `Papers.arxiv_2508_18994.mkdvTravellingProfile`, `mkdvTravellingProfile_eq_shifted_sech`,
  `mkdvTravellingProfile_one`, `kdvBellProfile_lt_mkdvTravellingProfile_at_one`,
  `mkdvTravellingProfile_asymmetry`, `mkdvTravellingProfile_satisfies_secondOrderODE`,
  `mkdvTravellingSoliton_isMKdVSolution`:
  the mKdV travelling wave `f_m(ξ) = 2 c exp(ξ √c) / (c + exp(2 ξ √c))`, its phase-shifted
  `sech` form, its `c = 1` specialization `f_m(ξ) = sech ξ`, and Fig. 1 peak/asymmetry
  properties (Eqs. 14–16).
* `Papers.arxiv_2508_18994.sineGordonKinkProfile`, `sineGordonAntiKinkProfile`,
  `sineGordonKinkProfile_first_integral`, `sineGordonAntiKinkProfile_first_integral`,
  `sineGordonKinkProfile_satisfies_ode`, `sineGordonAntiKinkProfile_satisfies_ode`,
  `sineGordonKink_isSineGordonSolution`, `sineGordonAntiKink_isSineGordonSolution`,
  `isSineGordonSolution_add_two_pi_mul_int`, `tendsto_sineGordonKinkProfile_atTop`,
  `tendsto_sineGordonKinkProfile_atBot`, `tendsto_sineGordonAntiKinkProfile_atTop`,
  `tendsto_sineGordonAntiKinkProfile_atBot`:
  the sine-Gordon kink and anti-kink solitons `G_±(ξ) = 4 arctan(exp(±γ ξ))` (Eqs. 17–19).

## Source correspondence

* `integrable.tex` (`arXiv:2508.18994v1`):
  - Eqs. (11)–(13) & Fig. 1 (`lines 78, 82, 86, 102–109`): `kdvBellProfile`,
    `kdvBellProfile_first_integral_artanh`, `kdvBellProfile_first_integral_artanh_nonpos`,
    `kdvBellProfile_satisfies_secondOrderODE`, `kdvBellSoliton_isKdVSolution`.
  - Eqs. (14)–(16) (`lines 91, 95, 99`): `mkdvTravellingProfile`,
    `mkdvTravellingProfile_eq_shifted_sech`, `mkdvTravellingProfile_one`,
    `kdvBellProfile_lt_mkdvTravellingProfile_at_one`, `mkdvTravellingProfile_asymmetry`,
    `mkdvTravellingSoliton_isMKdVSolution`.
  - Eqs. (17)–(19) & Figs. 2–3 (`lines 112, 116, 120`): `sineGordonKinkProfile`,
    `sineGordonAntiKinkProfile`, `sineGordonKinkProfile_first_integral`,
    `sineGordonKink_isSineGordonSolution`, `sineGordonAntiKink_isSineGordonSolution`.

## Formalization Notes

* Eq. (12) (`line 82`) writes `-(2 / √c) artanh(√(c - 2 f(ξ)) / √c) = ξ`, which holds on `ξ ≤ 0`
  (`kdvBellProfile_first_integral_artanh_nonpos`) and equals `-ξ` on `ξ ≥ 0`
  (`kdvBellProfile_first_integral_artanh`). See `Errata.lean` for counterexamples.
-/

public section

namespace Papers.arxiv_2508_18994

open Filter Topology

/-! ### KdV bell-type soliton (Eqs. 11–13) -/

/-- Bell-type soliton profile `f(ξ) = (c / 2) sech^2((√c / 2) ξ)` of the KdV equation (Eq. 13). -/
noncomputable def kdvBellProfile (c ξ : ℝ) : ℝ :=
  (c / 2) * (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹ ^ 2

/-- Function-level definitional equation for `kdvBellProfile`. -/
theorem kdvBellProfile_def (c : ℝ) :
    kdvBellProfile c = fun ξ ↦ (c / 2) * (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹ ^ 2 := by rfl

/-- Pointwise definitional equation for `kdvBellProfile`. -/
theorem kdvBellProfile_apply (c ξ : ℝ) :
    kdvBellProfile c ξ = (c / 2) * (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹ ^ 2 := by rfl

/-- Evenness of the KdV bell soliton `kdvBellProfile c (-ξ) = kdvBellProfile c ξ`. -/
@[simp]
lemma kdvBellProfile_neg (c ξ : ℝ) : kdvBellProfile c (-ξ) = kdvBellProfile c ξ := by
  simp [kdvBellProfile, Real.cosh_neg]

/-- Smoothness of `kdvBellProfile c` for every `c : ℝ`. -/
lemma contDiff_kdvBellProfile (c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kdvBellProfile c) := by
  unfold kdvBellProfile
  refine contDiff_const.mul
    (((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv ?_).pow 2)
  intro ξ
  exact (Real.cosh_pos _).ne'

/-- First-integral `artanh` relation (Eq. 12): for `c > 0` and `ξ ≥ 0`,
`-(2 / √c) artanh(√(c - 2 f(ξ)) / √c) = -ξ` (and `+ξ` for `ξ ≤ 0`). -/
theorem kdvBellProfile_first_integral_artanh {c ξ : ℝ} (hc : 0 < c) (hξ : 0 ≤ ξ) :
    -(2 / Real.sqrt c) * Real.artanh (Real.sqrt (c - 2 * kdvBellProfile c ξ) / Real.sqrt c) =
      -ξ := by
  set u := Real.sqrt c / 2 * ξ
  have hu : 0 ≤ u := mul_nonneg (div_nonneg (Real.sqrt_nonneg c) (by norm_num)) hξ
  have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsub : c - 2 * kdvBellProfile c ξ = c * Real.tanh u ^ 2 := by
    have h1 : 1 - (Real.cosh u)⁻¹ ^ 2 = Real.tanh u ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hch := Real.cosh_sq_sub_sinh_sq u
      field_simp [hcosh_ne]
      linarith
    calc
      c - 2 * kdvBellProfile c ξ = c * (1 - (Real.cosh u)⁻¹ ^ 2) := by
        dsimp [kdvBellProfile, u]
        ring
      _ = c * Real.tanh u ^ 2 := by rw [h1]
  have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hratio : Real.sqrt (c - 2 * kdvBellProfile c ξ) / Real.sqrt c = Real.tanh u := by
    rw [hsub, Real.sqrt_mul hc.le, Real.sqrt_sq (Real.tanh_nonneg hu)]
    field_simp [hsqrt_c_pos.ne']
  rw [hratio, Real.artanh_tanh]
  dsimp [u]
  field_simp [hsqrt_c_pos.ne']

/-- First-integral `artanh` relation (Eq. 12) on `ξ ≤ 0`, where the sign matches Eq. (12)
literally: `-(2 / √c) artanh(√(c - 2 f(ξ)) / √c) = ξ`. -/
theorem kdvBellProfile_first_integral_artanh_nonpos {c ξ : ℝ} (hc : 0 < c) (hξ : ξ ≤ 0) :
    -(2 / Real.sqrt c) * Real.artanh (Real.sqrt (c - 2 * kdvBellProfile c ξ) / Real.sqrt c) =
      ξ := by
  have h := kdvBellProfile_first_integral_artanh hc (neg_nonneg.mpr hξ)
  simpa [kdvBellProfile_neg] using h

/-- First and second derivatives of `kdvBellProfile c`. -/
lemma derivs_kdvBellProfile (c ξ : ℝ) :
    deriv (kdvBellProfile c) ξ =
      -c * (Real.sqrt c / 2) * Real.sinh (Real.sqrt c / 2 * ξ) *
        (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹ ^ 3 ∧
    deriv (deriv (kdvBellProfile c)) ξ =
      c * (Real.sqrt c / 2) ^ 2 *
        (2 * (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹ ^ 2 -
          3 * (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹ ^ 4) := by
  set a := Real.sqrt c / 2
  have hlin : ∀ y, HasDerivAt (fun z ↦ a * z) a y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul a
  have hsech : ∀ y, HasDerivAt (fun z ↦ (Real.cosh (a * z))⁻¹)
      (-a * Real.sinh (a * y) * (Real.cosh (a * y))⁻¹ ^ 2) y := fun y ↦
    ((hlin y).cosh.fun_inv (Real.cosh_pos _).ne').congr_deriv (by ring)
  have hd1 : ∀ y, deriv (kdvBellProfile c) y =
      -c * a * Real.sinh (a * y) * (Real.cosh (a * y))⁻¹ ^ 3 := by
    intro y
    have h1 := ((hsech y).fun_pow 2).const_mul (c / 2)
    have hfun : (fun z ↦ (c / 2) * (Real.cosh (a * z))⁻¹ ^ 2) = kdvBellProfile c := by rfl
    rw [← hfun, h1.deriv]
    ring
  refine ⟨hd1 ξ, ?_⟩
  have hfun1 : deriv (kdvBellProfile c) =
      fun y ↦ -c * a * Real.sinh (a * y) * (Real.cosh (a * y))⁻¹ ^ 3 := funext hd1
  rw [hfun1]
  have hsinh : HasDerivAt (fun z ↦ Real.sinh (a * z)) (a * Real.cosh (a * ξ)) ξ :=
    (hlin ξ).sinh.congr_deriv (by ring)
  have hsech3 : HasDerivAt (fun z ↦ (Real.cosh (a * z))⁻¹ ^ 3)
      (3 * (Real.cosh (a * ξ))⁻¹ ^ 2 * (-a * Real.sinh (a * ξ) * (Real.cosh (a * ξ))⁻¹ ^ 2)) ξ :=
    (hsech ξ).fun_pow 3
  have hprod := (hsinh.const_mul (-c * a)).fun_mul hsech3
  rw [hprod.deriv]
  have hch := Real.cosh_sq_sub_sinh_sq (a * ξ)
  have hch_ne : Real.cosh (a * ξ) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_sq : Real.sinh (a * ξ) ^ 2 = Real.cosh (a * ξ) ^ 2 - 1 := by linarith
  calc
    -c * a * (a * Real.cosh (a * ξ)) * (Real.cosh (a * ξ))⁻¹ ^ 3 +
        -c * a * Real.sinh (a * ξ) *
          (3 * (Real.cosh (a * ξ))⁻¹ ^ 2 * (-a * Real.sinh (a * ξ) * (Real.cosh (a * ξ))⁻¹ ^ 2)) =
      c * a ^ 2 * (3 * Real.sinh (a * ξ) ^ 2 * (Real.cosh (a * ξ))⁻¹ ^ 4 -
        (Real.cosh (a * ξ))⁻¹ ^ 2) := by
      field_simp [hch_ne]
      ring
    _ = c * a ^ 2 * (3 * (Real.cosh (a * ξ) ^ 2 - 1) * (Real.cosh (a * ξ))⁻¹ ^ 4 -
        (Real.cosh (a * ξ))⁻¹ ^ 2) := by rw [hsinh_sq]
    _ = c * a ^ 2 * (2 * (Real.cosh (a * ξ))⁻¹ ^ 2 - 3 * (Real.cosh (a * ξ))⁻¹ ^ 4) := by
      field_simp [hch_ne]
      ring

/-- The KdV bell profile solves the second-order reduced ODE `f'' + 3 f^2 - c f = 0` (Eq. 11)
for all `c ≥ 0`. -/
theorem kdvBellProfile_satisfies_secondOrderODE {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) :
    deriv (deriv (kdvBellProfile c)) ξ + 3 * kdvBellProfile c ξ ^ 2 -
      c * kdvBellProfile c ξ = 0 := by
  obtain ⟨_, h2⟩ := derivs_kdvBellProfile c ξ
  rw [h2]
  dsimp [kdvBellProfile]
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  set s := (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹
  calc
    c * (Real.sqrt c / 2) ^ 2 * (2 * s ^ 2 - 3 * s ^ 4) +
        3 * (c / 2 * s ^ 2) ^ 2 - c * (c / 2 * s ^ 2) =
      c * (Real.sqrt c ^ 2 / 4) * (2 * s ^ 2 - 3 * s ^ 4) +
        3 * (c / 2 * s ^ 2) ^ 2 - c * (c / 2 * s ^ 2) := by ring
    _ = c * (c / 4) * (2 * s ^ 2 - 3 * s ^ 4) +
        3 * (c / 2 * s ^ 2) ^ 2 - c * (c / 2 * s ^ 2) := by rw [hsq]
    _ = 0 := by ring

/-- Exact bridge relating `travellingWave (kdvBellProfile c) c` to canonical
`PaperLib.PDE.kdvSoliton 1 6 (Real.sqrt c / 2) 0` for `c ≥ 0`. -/
theorem travellingWave_kdvBellProfile_eq_kdvSoliton {c : ℝ} (hc : 0 ≤ c) (x t : ℝ) :
    travellingWave (kdvBellProfile c) c x t =
      PaperLib.PDE.kdvSoliton 1 6 (Real.sqrt c / 2) 0 t x := by
  rw [travellingWave_apply, kdvBellProfile_apply, PaperLib.PDE.kdvSoliton_def]
  dsimp only
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  have hamp : 12 * 1 * (Real.sqrt c / 2) ^ 2 / 6 = c / 2 := by
    calc
      12 * 1 * (Real.sqrt c / 2) ^ 2 / 6 = Real.sqrt c ^ 2 / 2 := by ring
      _ = c / 2 := by rw [hsq]
  have hspd : 4 * 1 * (Real.sqrt c / 2) ^ 2 * t = c * t := by
    calc
      4 * 1 * (Real.sqrt c / 2) ^ 2 * t = Real.sqrt c ^ 2 * t := by ring
      _ = c * t := by rw [hsq]
  rw [hamp, hspd, sub_zero]

/-- The KdV bell soliton `V(x, t) = (c / 2) sech^2((√c / 2)(x - c t))` (Eq. 13) solves the
KdV equation (Eq. 1) for every `c ≥ 0`, derived directly from canonical
`TauCeti.isKdVSolution_kdvSoliton`. -/
theorem kdvBellSoliton_isKdVSolution {c : ℝ} (hc : 0 ≤ c) :
    IsKdVSolution (travellingWave (kdvBellProfile c) c) := by
  rw [isKdVSolution_def]
  have hfun : (fun t x ↦ travellingWave (kdvBellProfile c) c x t) =
      PaperLib.PDE.kdvSoliton 1 6 (Real.sqrt c / 2) 0 := by
    ext t x
    exact travellingWave_kdvBellProfile_eq_kdvSoliton hc x t
  rw [hfun]
  exact PaperLib.PDE.isKdVSolution_kdvSoliton (β := 1) (α := 6) (κ := Real.sqrt c / 2) (x₀ := 0)
    (by norm_num)

/-- Spatial localization of the KdV bell soliton as `ξ → +∞` for `c > 0`. -/
theorem tendsto_kdvBellProfile_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (kdvBellProfile c) atTop (nhds 0) := by
  have hlin : Tendsto (fun ξ : ℝ ↦ Real.sqrt c / 2 * ξ) atTop atTop :=
    tendsto_id.const_mul_atTop (div_pos (Real.sqrt_pos.mpr hc) (by norm_num))
  have hinv : Tendsto (fun ξ : ℝ ↦ (Real.cosh (Real.sqrt c / 2 * ξ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atTop.comp hlin)
  have hlim : Tendsto (kdvBellProfile c) atTop (nhds (c / 2 * 0 ^ 2)) :=
    (hinv.pow 2).const_mul (c / 2)
  rwa [show c / 2 * (0 : ℝ) ^ 2 = 0 by ring] at hlim

/-- Spatial localization of the KdV bell soliton as `ξ → -∞` for `c > 0`. -/
theorem tendsto_kdvBellProfile_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (kdvBellProfile c) atBot (nhds 0) := by
  have h := (tendsto_kdvBellProfile_atTop hc).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, kdvBellProfile_neg] using h

/-! ### mKdV travelling wave and bell soliton (Eqs. 14–16) -/

/-- Travelling-wave profile `f_m(ξ) = 2 c exp(ξ √c) / (c + exp(2 ξ √c))` of the mKdV equation
(Eq. 15). -/
noncomputable def mkdvTravellingProfile (c ξ : ℝ) : ℝ :=
  (2 * c * Real.exp (ξ * Real.sqrt c)) / (c + Real.exp (2 * ξ * Real.sqrt c))

/-- Function-level definitional equation for `mkdvTravellingProfile`. -/
theorem mkdvTravellingProfile_def (c : ℝ) :
    mkdvTravellingProfile c =
      fun ξ ↦ (2 * c * Real.exp (ξ * Real.sqrt c)) / (c + Real.exp (2 * ξ * Real.sqrt c)) := by
  rfl

/-- Pointwise definitional equation for `mkdvTravellingProfile`. -/
theorem mkdvTravellingProfile_apply (c ξ : ℝ) :
    mkdvTravellingProfile c ξ =
      (2 * c * Real.exp (ξ * Real.sqrt c)) / (c + Real.exp (2 * ξ * Real.sqrt c)) := by
  rfl

/-- For `c > 0`, `mkdvTravellingProfile c ξ` equals the phase-shifted `sech` soliton
`√c sech(√c (ξ - log c / (2 √c)))`. -/
theorem mkdvTravellingProfile_eq_shifted_sech {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    mkdvTravellingProfile c ξ =
      Real.sqrt c * (Real.cosh (Real.sqrt c * (ξ - Real.log c / (2 * Real.sqrt c))))⁻¹ := by
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_ne : Real.sqrt c ≠ 0 := hsc_pos.ne'
  set α := Real.log c / 2
  have harg : Real.sqrt c * (ξ - Real.log c / (2 * Real.sqrt c)) = ξ * Real.sqrt c - α := by
    dsimp [α]
    field_simp [hsc_ne]
  have hexp_α : Real.exp α ^ 2 = c := by
    rw [← Real.exp_nat_mul]
    have h2α : (2 : ℕ) * α = Real.log c := by dsimp [α]; ring
    rw [h2α, Real.exp_log hc]
  have hexp_pos : 0 < Real.exp (ξ * Real.sqrt c) := Real.exp_pos _
  have hexp_α_pos : 0 < Real.exp α := Real.exp_pos _
  have hden1 : Real.cosh (ξ * Real.sqrt c - α) =
      (Real.exp (2 * ξ * Real.sqrt c) + c) /
        (2 * Real.exp (ξ * Real.sqrt c) * Real.exp α) := by
    rw [Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub]
    have h2 : Real.exp (2 * ξ * Real.sqrt c) = Real.exp (ξ * Real.sqrt c) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, ← hexp_α]
    field_simp [hexp_pos.ne', hexp_α_pos.ne']
  have hden_ne : c + Real.exp (2 * ξ * Real.sqrt c) ≠ 0 := by
    linarith [Real.exp_pos (2 * ξ * Real.sqrt c)]
  rw [harg, hden1]
  dsimp [mkdvTravellingProfile]
  calc
    (2 * c * Real.exp (ξ * Real.sqrt c)) / (c + Real.exp (2 * ξ * Real.sqrt c)) =
        (2 * (Real.sqrt c * Real.exp α) * Real.exp (ξ * Real.sqrt c)) /
          (c + Real.exp (2 * ξ * Real.sqrt c)) := by
      congr 1
      have hsc_eq : Real.sqrt c * Real.exp α = c := by
        calc
          Real.sqrt c * Real.exp α = Real.sqrt c * Real.sqrt (Real.exp α ^ 2) := by
            rw [Real.sqrt_sq hexp_α_pos.le]
          _ = Real.sqrt c * Real.sqrt c := by rw [hexp_α]
          _ = c := Real.mul_self_sqrt hc.le
      rw [hsc_eq]
    _ = Real.sqrt c * ((Real.exp (2 * ξ * Real.sqrt c) + c) /
          (2 * Real.exp (ξ * Real.sqrt c) * Real.exp α))⁻¹ := by
      field_simp [hden_ne, hexp_pos.ne', hexp_α_pos.ne']
      ring

/-- At unit speed `c = 1`, `mkdvTravellingProfile 1 ξ = sech ξ` (Eq. 16). -/
@[simp]
theorem mkdvTravellingProfile_one (ξ : ℝ) :
    mkdvTravellingProfile 1 ξ = (Real.cosh ξ)⁻¹ := by
  rw [mkdvTravellingProfile_eq_shifted_sech zero_lt_one]
  simp

/-- Peak amplitude of `kdvBellProfile c` at `ξ = 0` (`c / 2`, increasing with `c`; Fig. 1). -/
@[simp]
theorem kdvBellProfile_zero (c : ℝ) : kdvBellProfile c 0 = c / 2 := by
  simp [kdvBellProfile]

/-- Peak amplitude of `mkdvTravellingProfile c` (`√c`, increasing with `c`; Fig. 1). -/
theorem mkdvTravellingProfile_peak {c : ℝ} (hc : 0 < c) :
    mkdvTravellingProfile c (Real.log c / (2 * Real.sqrt c)) = Real.sqrt c := by
  rw [mkdvTravellingProfile_eq_shifted_sech hc, sub_self, mul_zero,
    Real.cosh_zero, inv_one, mul_one]

/-- Peak amplitude comparison at `c = 1` (Fig. 1(c)): `f(0) = 1/2 < 1 = f_m(0)`. -/
theorem kdvBellProfile_lt_mkdvTravellingProfile_at_one :
    kdvBellProfile 1 0 < mkdvTravellingProfile 1 0 := by
  simp
  norm_num

/-- Asymmetry of the mKdV travelling-wave profile `f_m` for `0 < c` with `c ≠ 1` (Fig. 1(a)–(b)):
`f_m(-ξ) ≠ f_m(ξ)` whenever `ξ ≠ 0`. -/
theorem mkdvTravellingProfile_asymmetry {c ξ : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (hξ : ξ ≠ 0) :
    mkdvTravellingProfile c (-ξ) ≠ mkdvTravellingProfile c ξ := by
  intro heq
  dsimp [mkdvTravellingProfile] at heq
  set e := Real.exp (ξ * Real.sqrt c)
  have he_pos : 0 < e := Real.exp_pos _
  have h1 : Real.exp ((-ξ) * Real.sqrt c) = e⁻¹ := by
    dsimp [e]
    rw [neg_mul, Real.exp_neg]
  have h2 : Real.exp (2 * (-ξ) * Real.sqrt c) = (e⁻¹) ^ 2 := by
    dsimp [e]
    rw [show 2 * (-ξ) * Real.sqrt c = (2 : ℕ) * (-(ξ * Real.sqrt c)) by ring,
      Real.exp_nat_mul, Real.exp_neg]
  have h3 : Real.exp (2 * ξ * Real.sqrt c) = e ^ 2 := by
    dsimp [e]
    rw [show 2 * ξ * Real.sqrt c = (2 : ℕ) * (ξ * Real.sqrt c) by ring, Real.exp_nat_mul]
  rw [h1, h2, h3] at heq
  have hd1 : c + (e⁻¹) ^ 2 ≠ 0 := by positivity
  have hd2 : c + e ^ 2 ≠ 0 := by positivity
  have hcross : (2 * c * e⁻¹) * (c + e ^ 2) = (2 * c * e) * (c + (e⁻¹) ^ 2) :=
    (div_eq_div_iff hd1 hd2).mp heq
  have hdiff : (c - 1) * (1 - e ^ 2) = 0 := by
    have hmul : 2 * c * e * ((c - 1) * (1 - e ^ 2)) = 0 := by
      calc
        2 * c * e * ((c - 1) * (1 - e ^ 2)) =
            e ^ 2 * ((2 * c * e⁻¹) * (c + e ^ 2) - (2 * c * e) * (c + (e⁻¹) ^ 2)) := by
          field_simp [he_pos.ne']
          ring
        _ = e ^ 2 * 0 := by rw [hcross, sub_self]
        _ = 0 := mul_zero _
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  rcases mul_eq_zero.mp hdiff with hc0 | he0
  · exact hc1 (sub_eq_zero.mp hc0)
  · have he1 : e = 1 := by nlinarith
    have harg0 : ξ * Real.sqrt c = 0 := Real.exp_injective (by simpa [e] using he1)
    rcases mul_eq_zero.mp harg0 with hξ0 | hsc0
    · exact hξ hξ0
    · exact (Real.sqrt_pos.mpr hc).ne' hsc0

/-- Smoothness of `mkdvTravellingProfile c` for `c > 0`. -/
lemma contDiff_mkdvTravellingProfile {c : ℝ} (hc : 0 < c) {n : WithTop ℕ∞} :
    ContDiff ℝ n (mkdvTravellingProfile c) := by
  have hfun : mkdvTravellingProfile c =
      fun ξ ↦ Real.sqrt c * (Real.cosh (Real.sqrt c * (ξ - Real.log c / (2 * Real.sqrt c))))⁻¹ :=
    funext (mkdvTravellingProfile_eq_shifted_sech hc)
  rw [hfun]
  refine contDiff_const.mul ((Real.contDiff_cosh.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).inv ?_)
  intro ξ
  exact (Real.cosh_pos _).ne'

/-- First and second derivatives of `f(ξ) = A sech(κ (ξ - ξ₀))`. -/
lemma derivs_scaled_sech (A κ ξ₀ ξ : ℝ) :
    deriv (fun y ↦ A * (Real.cosh (κ * (y - ξ₀)))⁻¹) ξ =
      -A * κ * Real.sinh (κ * (ξ - ξ₀)) * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 2 ∧
    deriv (deriv (fun y ↦ A * (Real.cosh (κ * (y - ξ₀)))⁻¹)) ξ =
      A * κ ^ 2 * ((Real.cosh (κ * (ξ - ξ₀)))⁻¹ - 2 * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 3) := by
  have hlin : ∀ y, HasDerivAt (fun z ↦ κ * (z - ξ₀)) κ y := fun y ↦ by
    simpa using ((hasDerivAt_id y).sub_const ξ₀).const_mul κ
  have hsech : ∀ y, HasDerivAt (fun z ↦ (Real.cosh (κ * (z - ξ₀)))⁻¹)
      (-κ * Real.sinh (κ * (y - ξ₀)) * (Real.cosh (κ * (y - ξ₀)))⁻¹ ^ 2) y := fun y ↦
    ((hlin y).cosh.fun_inv (Real.cosh_pos _).ne').congr_deriv (by ring)
  have hd1 : ∀ y, deriv (fun z ↦ A * (Real.cosh (κ * (z - ξ₀)))⁻¹) y =
      -A * κ * Real.sinh (κ * (y - ξ₀)) * (Real.cosh (κ * (y - ξ₀)))⁻¹ ^ 2 := by
    intro y
    exact (((hsech y).const_mul A).congr_deriv (by ring)).deriv
  refine ⟨hd1 ξ, ?_⟩
  have hfun1 : deriv (fun z ↦ A * (Real.cosh (κ * (z - ξ₀)))⁻¹) =
      fun y ↦ -A * κ * Real.sinh (κ * (y - ξ₀)) * (Real.cosh (κ * (y - ξ₀)))⁻¹ ^ 2 :=
    funext hd1
  rw [hfun1]
  have hsinh : HasDerivAt (fun z ↦ Real.sinh (κ * (z - ξ₀)))
      (κ * Real.cosh (κ * (ξ - ξ₀))) ξ :=
    (hlin ξ).sinh.congr_deriv (by ring)
  have hsech2 : HasDerivAt (fun z ↦ (Real.cosh (κ * (z - ξ₀)))⁻¹ ^ 2)
      (2 * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ *
        (-κ * Real.sinh (κ * (ξ - ξ₀)) * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 2)) ξ :=
    ((hsech ξ).fun_pow 2).congr_deriv (by simp)
  have hprod := (hsinh.const_mul (-A * κ)).fun_mul hsech2
  rw [hprod.deriv]
  have hch := Real.cosh_sq_sub_sinh_sq (κ * (ξ - ξ₀))
  have hch_ne : Real.cosh (κ * (ξ - ξ₀)) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_sq : Real.sinh (κ * (ξ - ξ₀)) ^ 2 = Real.cosh (κ * (ξ - ξ₀)) ^ 2 - 1 := by linarith
  calc
    -A * κ * (κ * Real.cosh (κ * (ξ - ξ₀))) * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 2 +
        -A * κ * Real.sinh (κ * (ξ - ξ₀)) *
          (2 * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ *
            (-κ * Real.sinh (κ * (ξ - ξ₀)) * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 2)) =
      A * κ ^ 2 * (2 * Real.sinh (κ * (ξ - ξ₀)) ^ 2 * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 3 -
        (Real.cosh (κ * (ξ - ξ₀)))⁻¹) := by
      field_simp [hch_ne]
      ring
    _ = A * κ ^ 2 * (2 * (Real.cosh (κ * (ξ - ξ₀)) ^ 2 - 1) * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 3 -
        (Real.cosh (κ * (ξ - ξ₀)))⁻¹) := by rw [hsinh_sq]
    _ = A * κ ^ 2 * ((Real.cosh (κ * (ξ - ξ₀)))⁻¹ - 2 * (Real.cosh (κ * (ξ - ξ₀)))⁻¹ ^ 3) := by
      field_simp [hch_ne]
      ring

/-- For every `c > 0`, `mkdvTravellingProfile c` solves `f_m'' + 2 f_m^3 - c f_m = 0`. -/
theorem mkdvTravellingProfile_satisfies_secondOrderODE {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    deriv (deriv (mkdvTravellingProfile c)) ξ + 2 * mkdvTravellingProfile c ξ ^ 3 -
      c * mkdvTravellingProfile c ξ = 0 := by
  have hfun : mkdvTravellingProfile c =
      fun y ↦ Real.sqrt c * (Real.cosh (Real.sqrt c * (y - Real.log c / (2 * Real.sqrt c))))⁻¹ :=
    funext (mkdvTravellingProfile_eq_shifted_sech hc)
  rw [hfun]
  obtain ⟨_, h2⟩ := derivs_scaled_sech (Real.sqrt c) (Real.sqrt c)
    (Real.log c / (2 * Real.sqrt c)) ξ
  rw [h2]
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  set s := (Real.cosh (Real.sqrt c * (ξ - Real.log c / (2 * Real.sqrt c))))⁻¹
  calc
    Real.sqrt c * Real.sqrt c ^ 2 * (s - 2 * s ^ 3) +
        2 * (Real.sqrt c * s) ^ 3 - c * (Real.sqrt c * s) =
      Real.sqrt c * Real.sqrt c ^ 2 * (s - 2 * s ^ 3) +
        2 * Real.sqrt c * Real.sqrt c ^ 2 * s ^ 3 - c * Real.sqrt c * s := by ring
    _ = Real.sqrt c * c * (s - 2 * s ^ 3) + 2 * Real.sqrt c * c * s ^ 3 - c * Real.sqrt c * s := by
      rw [hsq]
    _ = 0 := by ring

/-- The travelling wave `φ(x, t) = f_m(x - c t)` (Eq. 15) solves the mKdV equation (Eq. 2)
for every `c > 0`. -/
theorem mkdvTravellingSoliton_isMKdVSolution {c : ℝ} (hc : 0 < c) :
    IsMKdVSolution (travellingWave (mkdvTravellingProfile c) c) :=
  isMKdVSolution_travellingWave_of_secondOrderODE (contDiff_mkdvTravellingProfile hc) c
    (mkdvTravellingProfile_satisfies_secondOrderODE hc)

/-! ### Sine-Gordon kink and anti-kink solitons (Eqs. 17–19) -/

/-- Sine-Gordon kink profile `G_+(ξ) = 4 arctan(exp(γ ξ))` (Eq. 19, `+` sign). -/
noncomputable def sineGordonKinkProfile (γ ξ : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (γ * ξ))

/-- Function-level definitional equation for `sineGordonKinkProfile`. -/
theorem sineGordonKinkProfile_def (γ : ℝ) :
    sineGordonKinkProfile γ = fun ξ ↦ 4 * Real.arctan (Real.exp (γ * ξ)) := by rfl

/-- Pointwise definitional equation for `sineGordonKinkProfile`. -/
theorem sineGordonKinkProfile_apply (γ ξ : ℝ) :
    sineGordonKinkProfile γ ξ = 4 * Real.arctan (Real.exp (γ * ξ)) := by rfl

/-- Sine-Gordon anti-kink profile `G_-(ξ) = 4 arctan(exp(-γ ξ))` (Eq. 19, `-` sign). -/
noncomputable def sineGordonAntiKinkProfile (γ ξ : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (-γ * ξ))

/-- Function-level definitional equation for `sineGordonAntiKinkProfile`. -/
theorem sineGordonAntiKinkProfile_def (γ : ℝ) :
    sineGordonAntiKinkProfile γ = fun ξ ↦ 4 * Real.arctan (Real.exp (-γ * ξ)) := by rfl

/-- Pointwise definitional equation for `sineGordonAntiKinkProfile`. -/
theorem sineGordonAntiKinkProfile_apply (γ ξ : ℝ) :
    sineGordonAntiKinkProfile γ ξ = 4 * Real.arctan (Real.exp (-γ * ξ)) := by rfl

/-- Relation `sineGordonAntiKinkProfile γ ξ = sineGordonKinkProfile (-γ) ξ`. -/
lemma sineGordonAntiKinkProfile_eq_neg_param (γ ξ : ℝ) :
    sineGordonAntiKinkProfile γ ξ = sineGordonKinkProfile (-γ) ξ := by rfl

/-- Smoothness of `sineGordonKinkProfile γ`. -/
lemma contDiff_sineGordonKinkProfile (γ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sineGordonKinkProfile γ) := by
  unfold sineGordonKinkProfile
  exact contDiff_const.mul (Real.contDiff_arctan.comp (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id)))

/-- Smoothness of `sineGordonAntiKinkProfile γ`. -/
lemma contDiff_sineGordonAntiKinkProfile (γ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sineGordonAntiKinkProfile γ) := by
  rw [funext (sineGordonAntiKinkProfile_eq_neg_param γ)]
  exact contDiff_sineGordonKinkProfile (-γ)

/-- First and second derivatives of `G(ξ) = 4 arctan(exp(γ ξ))`, together with the sine identity
`sin(4 arctan(exp(γ ξ))) = -2 sinh(γ ξ) / cosh(γ ξ)^2`. -/
lemma derivs_sineGordonKinkProfile (γ ξ : ℝ) :
    deriv (sineGordonKinkProfile γ) ξ = 2 * γ * (Real.cosh (γ * ξ))⁻¹ ∧
    deriv (deriv (sineGordonKinkProfile γ)) ξ =
      -2 * γ ^ 2 * Real.sinh (γ * ξ) * (Real.cosh (γ * ξ))⁻¹ ^ 2 ∧
    Real.sin (sineGordonKinkProfile γ ξ) =
      -2 * Real.sinh (γ * ξ) * (Real.cosh (γ * ξ))⁻¹ ^ 2 := by
  have hlin : ∀ y, HasDerivAt (fun z ↦ γ * z) γ y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul γ
  have hexp : ∀ y, HasDerivAt (fun z ↦ Real.exp (γ * z)) (γ * Real.exp (γ * y)) y := fun y ↦
    (hlin y).exp.congr_deriv (by ring)
  have hd1 : ∀ y, deriv (sineGordonKinkProfile γ) y = 2 * γ * (Real.cosh (γ * y))⁻¹ := by
    intro y
    have h1 := ((hexp y).arctan).const_mul 4
    have hfun : (fun z ↦ 4 * Real.arctan (Real.exp (γ * z))) = sineGordonKinkProfile γ := rfl
    rw [← hfun, h1.deriv, Real.cosh_eq]
    have hep : Real.exp (γ * y) ≠ 0 := (Real.exp_pos _).ne'
    have hden1 : 1 + Real.exp (γ * y) ^ 2 ≠ 0 := by positivity
    have hden2 : (Real.exp (γ * y) + Real.exp (-(γ * y))) / 2 ≠ 0 := by
      linarith [Real.exp_pos (γ * y), Real.exp_pos (-(γ * y))]
    rw [Real.exp_neg]
    field_simp [hep, hden1, hden2]
    ring
  refine ⟨hd1 ξ, ?_, ?_⟩
  · have hfun1 : deriv (sineGordonKinkProfile γ) =
        fun y ↦ 2 * γ * (Real.cosh (γ * y))⁻¹ := funext hd1
    rw [hfun1]
    have hsech : HasDerivAt (fun z ↦ (Real.cosh (γ * z))⁻¹)
        (-γ * Real.sinh (γ * ξ) * (Real.cosh (γ * ξ))⁻¹ ^ 2) ξ :=
      ((hlin ξ).cosh.fun_inv (Real.cosh_pos _).ne').congr_deriv (by ring)
    exact ((hsech.const_mul (2 * γ)).congr_deriv (by ring)).deriv
  · set θ := Real.arctan (Real.exp (γ * ξ))
    have h4 : sineGordonKinkProfile γ ξ = 2 * (2 * θ) := by
      dsimp [sineGordonKinkProfile, θ]
      ring
    rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    have hsinθ : Real.sin θ = Real.exp (γ * ξ) / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) :=
      Real.sin_arctan _
    have hcosθ : Real.cos θ = 1 / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) :=
      Real.cos_arctan _
    rw [hsinθ, hcosθ]
    have hpos : 0 < 1 + Real.exp (γ * ξ) ^ 2 := by positivity
    have hsq : Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) ^ 2 = 1 + Real.exp (γ * ξ) ^ 2 :=
      Real.sq_sqrt hpos.le
    have hsq_ne : Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hden_ne : 1 + Real.exp (γ * ξ) ^ 2 ≠ 0 := hpos.ne'
    have hch_ne : Real.cosh (γ * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have hep : Real.exp (γ * ξ) ≠ 0 := (Real.exp_pos _).ne'
    calc
      2 * (2 * (Real.exp (γ * ξ) / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2)) *
          (1 / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2))) *
          (2 * (1 / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2)) ^ 2 - 1) =
        (4 * Real.exp (γ * ξ) * (1 - Real.exp (γ * ξ) ^ 2)) /
          (1 + Real.exp (γ * ξ) ^ 2) ^ 2 := by
        have hstep1 :
            2 * (2 * (Real.exp (γ * ξ) / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2)) *
                (1 / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2))) *
                (2 * (1 / Real.sqrt (1 + Real.exp (γ * ξ) ^ 2)) ^ 2 - 1) =
              (4 * Real.exp (γ * ξ) * (2 - Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) ^ 2)) /
                Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) ^ 4 := by
          field_simp [hsq_ne]
          ring
        rw [hstep1, show Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) ^ 4 =
            (Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) ^ 2) ^ 2 by ring, hsq]
        ring
      _ = -2 * Real.sinh (γ * ξ) * (Real.cosh (γ * ξ))⁻¹ ^ 2 := by
        rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
        field_simp [hden_ne, hch_ne, hep]
        ring

/-- First-integral identity (Eq. 18 with `A = γ^2`) for the sine-Gordon kink soliton:
`(1 / 2) (G_+'(ξ))^2 = γ^2 - γ^2 cos G_+(ξ)`. -/
theorem sineGordonKinkProfile_first_integral (γ ξ : ℝ) :
    (1 / 2 : ℝ) * deriv (sineGordonKinkProfile γ) ξ ^ 2 =
      γ ^ 2 - γ ^ 2 * Real.cos (sineGordonKinkProfile γ ξ) := by
  obtain ⟨hd1, _, _⟩ := derivs_sineGordonKinkProfile γ ξ
  rw [hd1]
  set θ := Real.arctan (Real.exp (γ * ξ))
  have h4 : sineGordonKinkProfile γ ξ = 2 * (2 * θ) := by
    dsimp [sineGordonKinkProfile, θ]
    ring
  rw [h4, Real.cos_two_mul, Real.cos_two_mul, Real.cos_arctan]
  have hpos : 0 < 1 + Real.exp (γ * ξ) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + Real.exp (γ * ξ) ^ 2) ^ 2 = 1 + Real.exp (γ * ξ) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hden_ne : 1 + Real.exp (γ * ξ) ^ 2 ≠ 0 := hpos.ne'
  have hch_ne : Real.cosh (γ * ξ) ≠ 0 := (Real.cosh_pos _).ne'
  have hep : Real.exp (γ * ξ) ≠ 0 := (Real.exp_pos _).ne'
  rw [div_pow, one_pow, hsq, Real.cosh_eq, Real.exp_neg]
  field_simp [hden_ne, hch_ne, hep]
  ring

/-- First-integral identity (Eq. 18 with `A = γ^2`) for the sine-Gordon anti-kink soliton:
`(1 / 2) (G_-'(ξ))^2 = γ^2 - γ^2 cos G_-(ξ)`. -/
theorem sineGordonAntiKinkProfile_first_integral (γ ξ : ℝ) :
    (1 / 2 : ℝ) * deriv (sineGordonAntiKinkProfile γ) ξ ^ 2 =
      γ ^ 2 - γ ^ 2 * Real.cos (sineGordonAntiKinkProfile γ ξ) := by
  have hfun : sineGordonAntiKinkProfile γ = sineGordonKinkProfile (-γ) :=
    funext (sineGordonAntiKinkProfile_eq_neg_param γ)
  rw [hfun]
  simpa using sineGordonKinkProfile_first_integral (-γ) ξ

/-- Both `G_+(ξ) = 4 arctan(exp(γ ξ))` and `G_-(ξ) = 4 arctan(exp(-γ ξ))` solve the reduced
sine-Gordon ODE `G''(ξ) = γ^2 sin G(ξ)` (Eq. 17) for every `γ : ℝ`. -/
theorem sineGordonKinkProfile_satisfies_ode (γ ξ : ℝ) :
    deriv (deriv (sineGordonKinkProfile γ)) ξ = γ ^ 2 * Real.sin (sineGordonKinkProfile γ ξ) := by
  obtain ⟨_, hd2, hsin⟩ := derivs_sineGordonKinkProfile γ ξ
  rw [hd2, hsin]
  ring

/-- Anti-kink profile `G_-(ξ) = 4 arctan(exp(-γ ξ))` solves `G''(ξ) = γ^2 sin G(ξ)` (Eq. 17). -/
theorem sineGordonAntiKinkProfile_satisfies_ode (γ ξ : ℝ) :
    deriv (deriv (sineGordonAntiKinkProfile γ)) ξ =
      γ ^ 2 * Real.sin (sineGordonAntiKinkProfile γ ξ) := by
  have hfun : sineGordonAntiKinkProfile γ = sineGordonKinkProfile (-γ) :=
    funext (sineGordonAntiKinkProfile_eq_neg_param γ)
  rw [hfun]
  simpa using sineGordonKinkProfile_satisfies_ode (-γ) ξ

/-- The sine-Gordon kink `U(x, t) = 4 arctan(exp(γ (x - c t)))` (Eq. 19, `+` sign) solves
`U_{xx} - U_{tt} = sin U` (Eq. 8) for all `|c| < 1` and `γ = (1 - c^2)^(-1/2)`. -/
theorem sineGordonKink_isSineGordonSolution {c : ℝ} (hc : |c| < 1) :
    let γ := (1 - c ^ 2) ^ (-(1 / 2 : ℝ))
    IsSineGordonSolution (travellingWave (sineGordonKinkProfile γ) c) := by
  intro γ
  exact (travellingWave_isSineGordonSolution_iff (contDiff_sineGordonKinkProfile γ) hc).mpr
    (sineGordonKinkProfile_satisfies_ode γ)

/-- The sine-Gordon anti-kink `U(x, t) = 4 arctan(exp(-γ (x - c t)))` (Eq. 19, `-` sign) solves
`U_{xx} - U_{tt} = sin U` (Eq. 8) for all `|c| < 1` and `γ = (1 - c^2)^(-1/2)`. -/
theorem sineGordonAntiKink_isSineGordonSolution {c : ℝ} (hc : |c| < 1) :
    let γ := (1 - c ^ 2) ^ (-(1 / 2 : ℝ))
    IsSineGordonSolution (travellingWave (sineGordonAntiKinkProfile γ) c) := by
  intro γ
  exact (travellingWave_isSineGordonSolution_iff (contDiff_sineGordonAntiKinkProfile γ) hc).mpr
    (sineGordonAntiKinkProfile_satisfies_ode γ)

/-- Gauge invariance of the sine-Gordon equation modulo `2 π` (repairing `line 66`'s `mod π`):
if `U` solves `U_{xx} - U_{tt} = sin U`, then so does `U + 2 k π` for every `k : ℤ`. -/
theorem isSineGordonSolution_add_two_pi_mul_int {U : ℝ → ℝ → ℝ} (hU : IsSineGordonSolution U)
    (k : ℤ) : IsSineGordonSolution (fun x t ↦ U x t + k * (2 * Real.pi)) := by
  rw [isSineGordonSolution_iff] at hU ⊢
  obtain ⟨hx_cd, ht_cd, hpde⟩ := hU
  refine ⟨fun t ↦ (hx_cd t).add contDiff_const, fun x ↦ (ht_cd x).add contDiff_const,
    fun x t ↦ ?_⟩
  have hx1 : (fun y ↦ partialX (fun a b ↦ U a b + k * (2 * Real.pi)) y t) =
      fun y ↦ partialX U y t := funext fun y ↦ by simp [partialX_apply]
  have hx2 : partialX2 (fun a b ↦ U a b + k * (2 * Real.pi)) x t = partialX2 U x t := by
    rw [partialX2_apply, hx1, ← partialX2_apply]
  have ht1 : (fun s ↦ partialT (fun a b ↦ U a b + k * (2 * Real.pi)) x s) =
      fun s ↦ partialT U x s := funext fun s ↦ by simp [partialT_apply]
  have ht2 : partialT2 (fun a b ↦ U a b + k * (2 * Real.pi)) x t = partialT2 U x t := by
    rw [partialT2_apply, ht1, ← partialT2_apply]
  rw [hx2, ht2, Real.sin_add_int_mul_two_pi]
  exact hpde x t

/-- Topological boundary behavior of the sine-Gordon kink: `G_+(ξ) → 2 π` as `ξ → +∞`
for `γ > 0`. -/
theorem tendsto_sineGordonKinkProfile_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (sineGordonKinkProfile γ) atTop (nhds (2 * Real.pi)) := by
  have hlin : Tendsto (fun ξ : ℝ ↦ γ * ξ) atTop atTop := tendsto_id.const_mul_atTop hγ
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (γ * ξ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hatan : Tendsto (fun ξ : ℝ ↦ Real.arctan (Real.exp (γ * ξ))) atTop (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hexp
  have h4 : Tendsto (sineGordonKinkProfile γ) atTop (nhds (4 * (Real.pi / 2))) :=
    hatan.const_mul 4
  rwa [show (4 * (Real.pi / 2) : ℝ) = 2 * Real.pi by ring] at h4

/-- Topological boundary behavior of the sine-Gordon kink: `G_+(ξ) → 0` as `ξ → -∞` for `γ > 0`. -/
theorem tendsto_sineGordonKinkProfile_atBot {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (sineGordonKinkProfile γ) atBot (nhds 0) := by
  have hlin : Tendsto (fun ξ : ℝ ↦ γ * ξ) atBot atBot := tendsto_id.const_mul_atBot hγ
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (γ * ξ)) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hatan : Tendsto (fun ξ : ℝ ↦ Real.arctan (Real.exp (γ * ξ))) atBot (nhds 0) := by
    have h := (Real.continuous_arctan.tendsto 0).comp hexp
    rwa [Real.arctan_zero] at h
  have h4 : Tendsto (sineGordonKinkProfile γ) atBot (nhds (4 * 0)) := hatan.const_mul 4
  simpa only [mul_zero] using h4

/-- Topological boundary behavior of the sine-Gordon anti-kink: `G_-(ξ) → 0` as `ξ → +∞`
for `γ > 0`. -/
theorem tendsto_sineGordonAntiKinkProfile_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (sineGordonAntiKinkProfile γ) atTop (nhds 0) := by
  have hfun : sineGordonAntiKinkProfile γ = fun ξ ↦ sineGordonKinkProfile γ (-ξ) :=
    funext fun ξ ↦ by simp [sineGordonAntiKinkProfile, sineGordonKinkProfile, neg_mul]
  rw [hfun]
  exact (tendsto_sineGordonKinkProfile_atBot hγ).comp tendsto_neg_atTop_atBot

/-- Topological boundary behavior of the sine-Gordon anti-kink: `G_-(ξ) → 2 π` as `ξ → -∞`
for `γ > 0`. -/
theorem tendsto_sineGordonAntiKinkProfile_atBot {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (sineGordonAntiKinkProfile γ) atBot (nhds (2 * Real.pi)) := by
  have hfun : sineGordonAntiKinkProfile γ = fun ξ ↦ sineGordonKinkProfile γ (-ξ) :=
    funext fun ξ ↦ by simp [sineGordonAntiKinkProfile, sineGordonKinkProfile, neg_mul]
  rw [hfun]
  exact (tendsto_sineGordonKinkProfile_atTop hγ).comp tendsto_neg_atBot_atTop

end Papers.arxiv_2508_18994
