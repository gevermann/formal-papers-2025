module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Susanto, N. Karjanto, "Discrete
   equations and auto-traveling kinks of the $ϕ^6$ model", arXiv:2512.22276 (v1),
   https://arxiv.org/abs/2512.22276v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Dispersion Relation and Driven Frenkel--Kontorova Kink Dynamics

Formalization of the linear dispersion relation and critical group velocity in Section IV
(`\label{auto}`, `\eqref{maxv}`, lines 263--268) and all of Appendix B (`\label{fk}`,
Eqs. `\eqref{fke}`--(34), lines 327--356) of H. Susanto and N. Karjanto,
*Discrete equations and auto-traveling kinks of the $\phi^6$ model*, `arXiv:2512.22276v1`.

## Main declarations

- Linear dispersion relation and critical group velocity (`\label{auto}`, `\eqref{maxv}`):
  `IsLinearizedPhononSolution`, `dispersionFreq`, `dispersionRelation_plane_wave`,
  `groupVelocity`, `groupVelocity_eq`, `criticalGroupVelocity`,
  `groupVelocity_abs_le_criticalGroupVelocity`, `groupVelocity_attains_criticalGroupVelocity`,
  `criticalGroupVelocity_one_tenth`.
- Driven Frenkel--Kontorova model (`\label{fk}`, `\eqref{fke}`--(34)):
  `IsDrivenFKSolution`, `drivenFK_uniform_equilibrium`, `fkKink`, `hasDerivAt_fkKink`,
  `fkKink_tendsto_atBot`, `fkKink_tendsto_atTop`, `fkKink_solves_sineGordon`,
  `fkKink_goldstoneNormSq`, `fkKink_drive_projection`, `fkKink_deriv_second_orth`,
  `drivenFK_kink_trajectory`.

## Source correspondence

- `25Christmas-arXiv.tex`:
  - Section IV (`\label{auto}`, `\eqref{maxv}`, lines 263--268):
    `IsLinearizedPhononSolution`, `dispersionFreq`, `dispersionRelation_plane_wave`,
    `groupVelocity`, `groupVelocity_eq`, `criticalGroupVelocity`,
    `groupVelocity_abs_le_criticalGroupVelocity`, `groupVelocity_attains_criticalGroupVelocity`,
    `criticalGroupVelocity_one_tenth`.
  - Appendix B (`\label{fk}`, `\eqref{fke}`--(34), lines 327--356):
    `IsDrivenFKSolution`, `drivenFK_uniform_equilibrium`,
    `drivenFK_no_uniform_equilibrium_of_one_lt_abs`, `fkKink`, `hasDerivAt_fkKink`,
    `fkKink_tendsto_atBot`, `fkKink_tendsto_atTop`, `fkKink_solves_sineGordon`,
    `fkKink_goldstoneNormSq`, `fkKink_drive_projection`, `fkKink_deriv_second_orth`,
    `drivenFK_kink_trajectory`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_22276

/-! ### Internal Calculus Helpers -/

private lemma iteratedDeriv_two_eq_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'' : ∀ x : ℝ, HasDerivAt f' (f'' x) x) (t : ℝ) :
    iteratedDeriv 2 f t = f'' t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun x ↦ (hf' x).deriv]
  exact (hf'' t).deriv

private lemma integrable_of_nonneg_hasDerivAt_of_tendsto {f f' : ℝ → ℝ} {m n : ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (hf'_nonneg : ∀ x : ℝ, 0 ≤ f' x)
    (hbot : Filter.Tendsto f Filter.atBot (nhds m))
    (htop : Filter.Tendsto f Filter.atTop (nhds n)) :
    MeasureTheory.Integrable f' := by
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
      fun x ↦ (hderiv x).deriv ▸ hf'_nonneg x
  have hm : ∀ x : ℝ, m ≤ f x := fun x ↦
    le_of_tendsto hbot ((Filter.eventually_le_atBot x).mono fun _ hy ↦ hmono hy)
  have hn : ∀ x : ℝ, f x ≤ n := fun x ↦
    ge_of_tendsto htop ((Filter.eventually_ge_atTop x).mono fun _ hy ↦ hmono hy)
  refine MeasureTheory.integrable_of_intervalIntegral_norm_bounded (n - m)
    (fun _ : ℕ ↦ hf'_cont.integrableOn_Ioc)
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall fun k : ℕ ↦ ?_)
  rw [funext fun x ↦ Real.norm_of_nonneg (hf'_nonneg x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv x) (hf'_cont.intervalIntegrable _ _)]
  dsimp only [Function.comp_apply]
  linarith [hn (k : ℝ), hm (-(k : ℝ))]

/-! ### Linear Dispersion Relation and Critical Group Velocity -/

/-- Linearized Klein--Gordon phonon equation
$\ddot{v}_n(t) = \frac{v_{n+1}(t) - 2v_n(t) + v_{n-1}(t)}{h^2} - v_n(t)$ around a
vacuum equilibrium. -/
def IsLinearizedPhononSolution (h : ℝ) (v : ℤ → ℝ → ℝ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), iteratedDeriv 2 (fun τ ↦ v n τ) t =
    (v (n + 1) t - 2 * v n t + v (n - 1) t) / h ^ 2 - v n t

@[simp]
lemma isLinearizedPhononSolution_iff (h : ℝ) (v : ℤ → ℝ → ℝ) :
    IsLinearizedPhononSolution h v ↔
      ∀ (n : ℤ) (t : ℝ), iteratedDeriv 2 (fun τ ↦ v n τ) t =
        (v (n + 1) t - 2 * v n t + v (n - 1) t) / h ^ 2 - v n t :=
  Iff.rfl

/-- Discrete linear dispersion frequency
$\omega(k) = \sqrt{1 + \frac{4 \sin^2(kh / 2)}{h^2}}$ for lattice spacing $h$ and
wavenumber $k$. -/
def dispersionFreq (h k : ℝ) : ℝ :=
  Real.sqrt (1 + 4 * Real.sin (k * h / 2) ^ 2 / h ^ 2)

lemma dispersionFreq_def (h k : ℝ) :
    dispersionFreq h k = Real.sqrt (1 + 4 * Real.sin (k * h / 2) ^ 2 / h ^ 2) :=
  rfl

private lemma one_le_dispersionFreq_inner (h k : ℝ) :
    1 ≤ 1 + 4 * Real.sin (k * h / 2) ^ 2 / h ^ 2 := by
  linarith [show 0 ≤ 4 * Real.sin (k * h / 2) ^ 2 / h ^ 2 by positivity]

/-- Positivity $\omega(k) > 0$ of the discrete dispersion frequency for all
$h, k \in \mathbb{R}$. -/
theorem dispersionFreq_pos (h k : ℝ) : 0 < dispersionFreq h k :=
  Real.sqrt_pos.mpr (by linarith [one_le_dispersionFreq_inner h k])

/-- Squared dispersion relation $\omega(k)^2 = 1 + \frac{4\sin^2(kh/2)}{h^2}$. -/
theorem dispersionFreq_sq (h k : ℝ) :
    dispersionFreq h k ^ 2 = 1 + 4 * Real.sin (k * h / 2) ^ 2 / h ^ 2 :=
  Real.sq_sqrt (by linarith [one_le_dispersionFreq_inner h k])

private lemma cos_half_angle_identity (δ : ℝ) :
    Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
  have hcos2m := Real.cos_two_mul (δ / 2)
  rw [show 2 * (δ / 2) = δ by ring, Real.cos_sq' (δ / 2)] at hcos2m
  linarith

private lemma cos_finite_difference (θ δ : ℝ) :
    Real.cos (θ + δ) - 2 * Real.cos θ + Real.cos (θ - δ) =
      -4 * Real.sin (δ / 2) ^ 2 * Real.cos θ := by
  have h1 : Real.cos (θ + δ) + Real.cos (θ - δ) = 2 * Real.cos θ * Real.cos δ := by
    rw [Real.cos_add, Real.cos_sub]; ring
  calc Real.cos (θ + δ) - 2 * Real.cos θ + Real.cos (θ - δ)
      = (Real.cos (θ + δ) + Real.cos (θ - δ)) - 2 * Real.cos θ := by ring
    _ = 2 * Real.cos θ * (1 - 2 * Real.sin (δ / 2) ^ 2) - 2 * Real.cos θ := by
          rw [h1, cos_half_angle_identity δ]
    _ = -4 * Real.sin (δ / 2) ^ 2 * Real.cos θ := by ring

private lemma sin_finite_difference (θ δ : ℝ) :
    Real.sin (θ + δ) - 2 * Real.sin θ + Real.sin (θ - δ) =
      -4 * Real.sin (δ / 2) ^ 2 * Real.sin θ := by
  have h1 : Real.sin (θ + δ) + Real.sin (θ - δ) = 2 * Real.sin θ * Real.cos δ := by
    rw [Real.sin_add, Real.sin_sub]; ring
  calc Real.sin (θ + δ) - 2 * Real.sin θ + Real.sin (θ - δ)
      = (Real.sin (θ + δ) + Real.sin (θ - δ)) - 2 * Real.sin θ := by ring
    _ = 2 * Real.sin θ * (1 - 2 * Real.sin (δ / 2) ^ 2) - 2 * Real.sin θ := by
          rw [h1, cos_half_angle_identity δ]
    _ = -4 * Real.sin (δ / 2) ^ 2 * Real.sin θ := by ring

/-- Plane waves $v_n(t) = \cos(knh - \omega(k)t)$ and $v_n(t) = \sin(knh - \omega(k)t)$
with $\omega(k) = \sqrt{1 + 4\sin^2(kh/2)/h^2}$ solve the linearized phonon equation for
any $h \neq 0$. -/
theorem dispersionRelation_plane_wave {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    IsLinearizedPhononSolution h
      (fun (n : ℤ) (t : ℝ) ↦ Real.cos (k * (n : ℝ) * h - dispersionFreq h k * t)) ∧
    IsLinearizedPhononSolution h
      (fun (n : ℤ) (t : ℝ) ↦ Real.sin (k * (n : ℝ) * h - dispersionFreq h k * t)) := by
  set ω := dispersionFreq h k
  have hω2 : ω ^ 2 = 1 + 4 * Real.sin (k * h / 2) ^ 2 / h ^ 2 := dispersionFreq_sq h k
  have hphase : ∀ (φ τ : ℝ), HasDerivAt (fun s ↦ φ - ω * s) (-ω) τ := fun φ τ ↦ by
    simpa using ((hasDerivAt_id τ).const_mul ω).const_sub φ
  refine ⟨fun n t ↦ ?_, fun n t ↦ ?_⟩
  · set φ := k * (n : ℝ) * h
    have h1 : ∀ τ : ℝ, HasDerivAt (fun s ↦ Real.cos (φ - ω * s))
        (ω * Real.sin (φ - ω * τ)) τ :=
      fun τ ↦ (hphase φ τ).cos.congr_deriv (by ring)
    have h2 : ∀ τ : ℝ, HasDerivAt (fun s ↦ ω * Real.sin (φ - ω * s))
        (-(ω ^ 2 * Real.cos (φ - ω * τ))) τ :=
      fun τ ↦ ((hphase φ τ).sin.const_mul ω).congr_deriv (by ring)
    rw [iteratedDeriv_two_eq_of_hasDerivAt h1 h2 t]
    dsimp only
    rw [show k * ((n + 1 : ℤ) : ℝ) * h - ω * t = (φ - ω * t) + k * h by
          push_cast; simp only [φ]; ring,
        show k * ((n - 1 : ℤ) : ℝ) * h - ω * t = (φ - ω * t) - k * h by
          push_cast; simp only [φ]; ring,
        cos_finite_difference (φ - ω * t) (k * h), hω2]
    field_simp [hh]; simp only [φ]; ring
  · set φ := k * (n : ℝ) * h
    have h1 : ∀ τ : ℝ, HasDerivAt (fun s ↦ Real.sin (φ - ω * s))
        (-ω * Real.cos (φ - ω * τ)) τ :=
      fun τ ↦ (hphase φ τ).sin.congr_deriv (by ring)
    have h2 : ∀ τ : ℝ, HasDerivAt (fun s ↦ -ω * Real.cos (φ - ω * s))
        (-(ω ^ 2 * Real.sin (φ - ω * τ))) τ :=
      fun τ ↦ ((hphase φ τ).cos.const_mul (-ω)).congr_deriv (by ring)
    rw [iteratedDeriv_two_eq_of_hasDerivAt h1 h2 t]
    dsimp only
    rw [show k * ((n + 1 : ℤ) : ℝ) * h - ω * t = (φ - ω * t) + k * h by
          push_cast; simp only [φ]; ring,
        show k * ((n - 1 : ℤ) : ℝ) * h - ω * t = (φ - ω * t) - k * h by
          push_cast; simp only [φ]; ring,
        sin_finite_difference (φ - ω * t) (k * h), hω2]
    field_simp [hh]; simp only [φ]; ring

/-- Linear group velocity $v_g(k) = \frac{\partial \omega}{\partial k}$ of the discrete
dispersion relation. -/
def groupVelocity (h k : ℝ) : ℝ :=
  deriv (dispersionFreq h) k

lemma groupVelocity_def (h k : ℝ) :
    groupVelocity h k = deriv (dispersionFreq h) k :=
  rfl

/-- Derivative $\omega'(k) = \frac{\sin(kh)}{h\,\omega(k)}$ of the discrete dispersion
frequency for $h \neq 0$. -/
theorem hasDerivAt_dispersionFreq {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    HasDerivAt (dispersionFreq h) (Real.sin (k * h) / (h * dispersionFreq h k)) k := by
  have ha : HasDerivAt (fun κ ↦ κ * h / 2) (h / 2) k := by
    simpa using ((hasDerivAt_id k).mul_const h).div_const 2
  have hinner : HasDerivAt (fun κ ↦ 1 + 4 * Real.sin (κ * h / 2) ^ 2 / h ^ 2)
      (4 * (2 * Real.sin (k * h / 2) ^ 1 * (Real.cos (k * h / 2) * (h / 2))) / h ^ 2) k :=
    (((ha.sin.pow 2).const_mul 4).div_const (h ^ 2)).const_add 1
  have hsqrt : HasDerivAt (dispersionFreq h)
      ((4 * (2 * Real.sin (k * h / 2) ^ 1 * (Real.cos (k * h / 2) * (h / 2))) / h ^ 2) /
        (2 * dispersionFreq h k)) k :=
    hinner.sqrt (by linarith [one_le_dispersionFreq_inner h k])
  have hsin_double : Real.sin (k * h) = 2 * Real.sin (k * h / 2) * Real.cos (k * h / 2) := by
    have hsin2m := Real.sin_two_mul (k * h / 2)
    rwa [show 2 * (k * h / 2) = k * h by ring] at hsin2m
  have hω_ne : dispersionFreq h k ≠ 0 := (dispersionFreq_pos h k).ne'
  refine hsqrt.congr_deriv ?_
  rw [hsin_double]; field_simp [hh, hω_ne]; ring

/-- Explicit formula $v_g(k) = \frac{\sin(kh)}{h\,\omega(k)}$ for the discrete group
velocity ($h \neq 0$). -/
theorem groupVelocity_eq {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    groupVelocity h k = Real.sin (k * h) / (h * dispersionFreq h k) :=
  (hasDerivAt_dispersionFreq hh k).deriv

/-- Critical (maximal) group velocity
$v_c(h) = \sqrt{1 + \frac{h^2}{2} - \frac{h^3/2 + 2h}{\sqrt{4 + h^2}}}$. -/
def criticalGroupVelocity (h : ℝ) : ℝ :=
  Real.sqrt (1 + h ^ 2 / 2 - (h ^ 3 / 2 + 2 * h) / Real.sqrt (4 + h ^ 2))

lemma criticalGroupVelocity_def (h : ℝ) :
    criticalGroupVelocity h =
      Real.sqrt (1 + h ^ 2 / 2 - (h ^ 3 / 2 + 2 * h) / Real.sqrt (4 + h ^ 2)) :=
  rfl

private def critCos (h : ℝ) : ℝ :=
  1 + h ^ 2 / 2 - (h / 2) * Real.sqrt (4 + h ^ 2)

private lemma critCos_eq_radicand (h : ℝ) :
    1 + h ^ 2 / 2 - (h ^ 3 / 2 + 2 * h) / Real.sqrt (4 + h ^ 2) = critCos h := by
  have hs_pos : 0 < Real.sqrt (4 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (4 + h ^ 2) ^ 2 = 4 + h ^ 2 := Real.sq_sqrt (by positivity)
  unfold critCos
  rw [show h ^ 3 / 2 + 2 * h = (h / 2) * Real.sqrt (4 + h ^ 2) ^ 2 by rw [hs_sq]; ring]
  field_simp [hs_pos.ne']

private lemma critCos_quad_eq (h : ℝ) :
    critCos h * (h ^ 2 + 2) - 1 = critCos h ^ 2 := by
  have hs_sq : Real.sqrt (4 + h ^ 2) ^ 2 = 4 + h ^ 2 := Real.sq_sqrt (by positivity)
  unfold critCos
  linear_combination -(h ^ 2 / 4) * hs_sq

private lemma critCos_pos_and_lt_one {h : ℝ} (hh : 0 < h) :
    0 < critCos h ∧ critCos h < 1 := by
  have hs_pos : 0 < Real.sqrt (4 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (4 + h ^ 2) ^ 2 = 4 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hs_gt : h < Real.sqrt (4 + h ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (4 + h ^ 2) - h)]
  exact ⟨by nlinarith [critCos_quad_eq h, sq_nonneg (critCos h)], by unfold critCos; nlinarith⟩

/-- Positivity $v_c(h) > 0$ of the critical group velocity for every $h > 0$. -/
theorem criticalGroupVelocity_pos {h : ℝ} (hh : 0 < h) :
    0 < criticalGroupVelocity h := by
  rw [criticalGroupVelocity_def, critCos_eq_radicand]
  exact Real.sqrt_pos.mpr (critCos_pos_and_lt_one hh).1

/-- Squared critical group velocity $v_c(h)^2 = 1 + \frac{h^2}{2} - \frac{h}{2}\sqrt{4 + h^2}$
for $h > 0$. -/
theorem criticalGroupVelocity_sq {h : ℝ} (hh : 0 < h) :
    criticalGroupVelocity h ^ 2 = 1 + h ^ 2 / 2 - (h / 2) * Real.sqrt (4 + h ^ 2) := by
  rw [criticalGroupVelocity_def, critCos_eq_radicand]
  exact Real.sq_sqrt (critCos_pos_and_lt_one hh).1.le

private lemma groupVelocity_sq_eq {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    groupVelocity h k ^ 2 =
      (1 - Real.cos (k * h) ^ 2) / (h ^ 2 + 2 - 2 * Real.cos (k * h)) := by
  rw [groupVelocity_eq hh k, div_pow, mul_pow, dispersionFreq_sq h k]
  have hhalf : 4 * Real.sin (k * h / 2) ^ 2 = 2 - 2 * Real.cos (k * h) := by
    linarith [cos_half_angle_identity (k * h)]
  have hdenom : 0 < h ^ 2 + 2 - 2 * Real.cos (k * h) := by
    linarith [Real.cos_le_one (k * h), sq_pos_of_ne_zero hh]
  rw [Real.sin_sq (k * h), hhalf]
  field_simp [hh, hdenom.ne']; ring

/-- Upper bound $|v_g(k)| \le v_c(h)$ for all $h > 0$ and all wavenumbers $k \in \mathbb{R}$. -/
theorem groupVelocity_abs_le_criticalGroupVelocity {h : ℝ} (hh : 0 < h) (k : ℝ) :
    |groupVelocity h k| ≤ criticalGroupVelocity h := by
  have hsq_le : groupVelocity h k ^ 2 ≤ criticalGroupVelocity h ^ 2 := by
    rw [groupVelocity_sq_eq hh.ne' k, criticalGroupVelocity_sq hh]
    set c := Real.cos (k * h)
    have hdenom : 0 < h ^ 2 + 2 - 2 * c := by nlinarith [Real.cos_le_one (k * h)]
    have hdiff : critCos h - (1 - c ^ 2) / (h ^ 2 + 2 - 2 * c) =
        (c - critCos h) ^ 2 / (h ^ 2 + 2 - 2 * c) := by
      rw [sub_div' hdenom.ne']; congr 1; linear_combination critCos_quad_eq h
    have hnonneg : 0 ≤ (c - critCos h) ^ 2 / (h ^ 2 + 2 - 2 * c) := by positivity
    change (1 - c ^ 2) / (h ^ 2 + 2 - 2 * c) ≤ critCos h
    linarith
  have hvc_nonneg : 0 ≤ criticalGroupVelocity h := (criticalGroupVelocity_pos hh).le
  have habs_sq : |groupVelocity h k| ^ 2 ≤ criticalGroupVelocity h ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (groupVelocity h k)]

/-- Attainment of the critical group velocity: for every $h > 0$, there exists
$k_c \in (0, \pi / h)$ satisfying $\cos(k_c h) = 1 + \frac{h^2}{2} - \frac{h}{2}\sqrt{4 + h^2}$
such that $v_g(k_c) = v_c(h)$. -/
theorem groupVelocity_attains_criticalGroupVelocity {h : ℝ} (hh : 0 < h) :
    ∃ k_c ∈ Set.Ioo 0 (Real.pi / h),
      Real.cos (k_c * h) = 1 + h ^ 2 / 2 - (h / 2) * Real.sqrt (4 + h ^ 2) ∧
      groupVelocity h k_c = criticalGroupVelocity h := by
  obtain ⟨hc0_pos, hc0_lt_one⟩ := critCos_pos_and_lt_one hh
  set θ_c := Real.arccos (critCos h)
  have hθ_pos : 0 < θ_c := Real.arccos_pos.mpr hc0_lt_one
  have hθ_lt_pi : θ_c < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hmul : θ_c / h * h = θ_c := div_mul_cancel₀ θ_c hh.ne'
  have hcos_eq : Real.cos (θ_c / h * h) = critCos h := by
    rw [hmul]; exact Real.cos_arccos (by linarith) hc0_lt_one.le
  refine ⟨θ_c / h, ⟨div_pos hθ_pos hh, (div_lt_div_iff_of_pos_right hh).mpr hθ_lt_pi⟩,
    hcos_eq, ?_⟩
  have hsin_pos : 0 < Real.sin (θ_c / h * h) := by
    rw [hmul]; exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hvg_pos : 0 < groupVelocity h (θ_c / h) := by
    rw [groupVelocity_eq hh.ne']
    exact div_pos hsin_pos (mul_pos hh (dispersionFreq_pos h (θ_c / h)))
  have hvg_sq : groupVelocity h (θ_c / h) ^ 2 = criticalGroupVelocity h ^ 2 := by
    rw [groupVelocity_sq_eq hh.ne', criticalGroupVelocity_sq hh, hcos_eq]
    change (1 - critCos h ^ 2) / (h ^ 2 + 2 - 2 * critCos h) = critCos h
    have hdenom : 0 < h ^ 2 + 2 - 2 * critCos h := by nlinarith
    rw [div_eq_iff hdenom.ne']
    linarith [critCos_quad_eq h]
  nlinarith [criticalGroupVelocity_pos hh]

/-- Numerical estimate $0.94 < v_c(0.1) < 0.96$ ($v_c(0.1) \approx 0.95$). -/
theorem criticalGroupVelocity_one_tenth :
    0.94 < criticalGroupVelocity (1 / 10) ∧ criticalGroupVelocity (1 / 10) < 0.96 := by
  have hsq : criticalGroupVelocity (1 / 10) ^ 2 = 201 / 200 - Real.sqrt 401 / 200 := by
    rw [criticalGroupVelocity_sq (by norm_num)]
    have hs401 : Real.sqrt (4 + (1 / 10 : ℝ) ^ 2) = Real.sqrt 401 / 10 := by
      rw [show (4 : ℝ) + (1 / 10 : ℝ) ^ 2 = 401 / 100 by norm_num,
        Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hs401]; ring
  have hs_gt : (20 : ℝ) < Real.sqrt 401 := by
    rw [show (20 : ℝ) = Real.sqrt (20 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt : Real.sqrt 401 < (201 / 10 : ℝ) := by
    rw [show (201 / 10 : ℝ) = Real.sqrt ((201 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < criticalGroupVelocity (1 / 10) := criticalGroupVelocity_pos (by norm_num)
  constructor <;> nlinarith

/-! ### Appendix B: Driven Frenkel--Kontorova Model -/

/-- Driven Frenkel--Kontorova lattice equation
$\ddot{\phi}_n = \frac{\phi_{n+1} - 2\phi_n + \phi_{n-1}}{h^2} - \sin(\phi_n) + \gamma$. -/
def IsDrivenFKSolution (h γ : ℝ) (φ : ℤ → ℝ → ℝ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), iteratedDeriv 2 (fun τ ↦ φ n τ) t =
    (φ (n + 1) t - 2 * φ n t + φ (n - 1) t) / h ^ 2 - Real.sin (φ n t) + γ

@[simp]
lemma isDrivenFKSolution_iff (h γ : ℝ) (φ : ℤ → ℝ → ℝ) :
    IsDrivenFKSolution h γ φ ↔
      ∀ (n : ℤ) (t : ℝ), iteratedDeriv 2 (fun τ ↦ φ n τ) t =
        (φ (n + 1) t - 2 * φ n t + φ (n - 1) t) / h ^ 2 - Real.sin (φ n t) + γ :=
  Iff.rfl

/-- For $|\gamma| \le 1$, the homogeneous states $\phi_n(t) = \arcsin\gamma$ and
$\phi_n(t) = 2\pi + \arcsin\gamma$ are exact equilibria of the driven Frenkel--Kontorova
equation. -/
theorem drivenFK_uniform_equilibrium (h : ℝ) {γ : ℝ} (hγ1 : -1 ≤ γ) (hγ2 : γ ≤ 1) :
    IsDrivenFKSolution h γ (fun _ _ ↦ Real.arcsin γ) ∧
    IsDrivenFKSolution h γ (fun _ _ ↦ 2 * Real.pi + Real.arcsin γ) := by
  refine ⟨fun _ t ↦ ?_, fun _ t ↦ ?_⟩
  · dsimp only
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const, Real.sin_arcsin hγ1 hγ2]
    ring
  · dsimp only
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const, Real.sin_add,
      Real.sin_two_pi, Real.cos_two_pi, Real.sin_arcsin hγ1 hγ2]
    ring

/-- For $|\gamma| > 1$, no spatially and temporally uniform state $\phi_n(t) = \phi_0$
solves the driven Frenkel--Kontorova equation. -/
theorem drivenFK_no_uniform_equilibrium_of_one_lt_abs (h : ℝ) {γ : ℝ} (hγ : 1 < |γ|)
    (φ₀ : ℝ) : ¬ IsDrivenFKSolution h γ (fun _ _ ↦ φ₀) := by
  intro hsol
  have heq := hsol 0 0
  dsimp only at heq
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const] at heq
  have hsin : Real.sin φ₀ = γ := by linarith [show (φ₀ - 2 * φ₀ + φ₀) / h ^ 2 = 0 by ring]
  linarith [hsin ▸ Real.abs_sin_le_one φ₀]

/-- Continuum sine-Gordon / Frenkel--Kontorova kink profile
$\phi_{FK}(x) = 4\arctan(\exp x)$. -/
def fkKink (x : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp x)

lemma fkKink_def (x : ℝ) :
    fkKink x = 4 * Real.arctan (Real.exp x) :=
  rfl

/-- Spatial derivative $\phi_{FK}'(x) = \frac{4 e^x}{1 + e^{2x}}$ of the Frenkel--Kontorova
kink profile. -/
theorem hasDerivAt_fkKink (x : ℝ) :
    HasDerivAt fkKink (4 * Real.exp x / (1 + Real.exp x ^ 2)) x :=
  (((Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)).const_mul 4).congr_deriv
    (by ring)

lemma deriv_fkKink (x : ℝ) :
    deriv fkKink x = 4 * Real.exp x / (1 + Real.exp x ^ 2) :=
  (hasDerivAt_fkKink x).deriv

private lemma deriv_fkKink_nonneg (x : ℝ) : 0 ≤ deriv fkKink x := by
  rw [deriv_fkKink]; positivity

private lemma continuous_deriv_fkKink : Continuous (deriv fkKink) := by
  rw [funext deriv_fkKink]
  fun_prop (disch := intro x; positivity)

/-- Lower asymptotic limit $\lim_{x \to -\infty} \phi_{FK}(x) = 0$. -/
theorem fkKink_tendsto_atBot :
    Filter.Tendsto fkKink Filter.atBot (nhds 0) := by
  have h1 : Filter.Tendsto (fun x ↦ Real.arctan (Real.exp x)) Filter.atBot
      (nhds (Real.arctan 0)) :=
    Real.continuous_arctan.continuousAt.tendsto.comp Real.tendsto_exp_atBot
  rw [Real.arctan_zero] at h1
  have hmul := h1.const_mul 4
  rwa [mul_zero] at hmul

/-- Upper asymptotic limit $\lim_{x \to +\infty} \phi_{FK}(x) = 2\pi$. -/
theorem fkKink_tendsto_atTop :
    Filter.Tendsto fkKink Filter.atTop (nhds (2 * Real.pi)) := by
  have h1 : Filter.Tendsto (fun x ↦ Real.arctan (Real.exp x)) Filter.atTop
      (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
  have hmul := h1.const_mul 4
  rwa [show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at hmul

lemma deriv_fkKink_eq_two_sin_half (x : ℝ) :
    deriv fkKink x = 2 * Real.sin (fkKink x / 2) := by
  rw [deriv_fkKink, fkKink_def, show 4 * Real.arctan (Real.exp x) / 2 =
    2 * Real.arctan (Real.exp x) by ring, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + Real.exp x ^ 2 := by positivity
  have hsq : Real.sqrt (1 + Real.exp x ^ 2) ^ 2 = 1 + Real.exp x ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  nlinarith

private lemma hasDerivAt_deriv_fkKink (x : ℝ) :
    HasDerivAt (deriv fkKink) (Real.sin (fkKink x)) x := by
  rw [funext deriv_fkKink_eq_two_sin_half]
  have hhalf : HasDerivAt (fun z ↦ fkKink z / 2) ((2 * Real.sin (fkKink x / 2)) / 2) x := by
    have hk := hasDerivAt_fkKink x
    rw [← deriv_fkKink x, deriv_fkKink_eq_two_sin_half x] at hk
    exact hk.div_const 2
  have hsin_double : Real.sin (fkKink x) =
      2 * Real.sin (fkKink x / 2) * Real.cos (fkKink x / 2) := by
    have hsin2m := Real.sin_two_mul (fkKink x / 2)
    rwa [show 2 * (fkKink x / 2) = fkKink x by ring] at hsin2m
  exact (hhalf.sin.const_mul 2).congr_deriv (by rw [hsin_double]; ring)

/-- The kink profile $\phi_{FK}(x) = 4\arctan(\exp x)$ solves the static continuum
sine-Gordon equation $\phi_{FK}''(x) = \sin(\phi_{FK}(x))$. -/
theorem fkKink_solves_sineGordon (x : ℝ) :
    iteratedDeriv 2 fkKink x = Real.sin (fkKink x) :=
  iteratedDeriv_two_eq_of_hasDerivAt
    (fun y ↦ (hasDerivAt_fkKink y).deriv ▸ hasDerivAt_fkKink y)
    hasDerivAt_deriv_fkKink x

private lemma integrable_deriv_fkKink : MeasureTheory.Integrable (deriv fkKink) :=
  integrable_of_nonneg_hasDerivAt_of_tendsto
    (fun x ↦ (hasDerivAt_fkKink x).deriv ▸ hasDerivAt_fkKink x)
    continuous_deriv_fkKink deriv_fkKink_nonneg fkKink_tendsto_atBot fkKink_tendsto_atTop

/-- Goldstone-mode normalization integral
$\int_{-\infty}^{\infty} (\phi_{FK}'(x))^2 \, dx = 8$ for the Frenkel--Kontorova kink. -/
theorem fkKink_goldstoneNormSq :
    ∫ x : ℝ, (deriv fkKink x) ^ 2 = 8 := by
  let F : ℝ → ℝ := fun x ↦ -8 / (1 + Real.exp x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F ((deriv fkKink x) ^ 2) x := fun x ↦ by
    have hexp2 : HasDerivAt (fun y ↦ 1 + Real.exp y ^ 2)
        (2 * Real.exp x ^ 1 * Real.exp x) x :=
      ((Real.hasDerivAt_exp x).pow 2).const_add 1
    have hne : 1 + Real.exp x ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_const x (-8)).div hexp2 hne).congr_deriv ?_
    rw [deriv_fkKink]; field_simp [hne]; ring
  have hbot : Filter.Tendsto F Filter.atBot (nhds (-8)) := by
    have hden : Filter.Tendsto (fun x ↦ 1 + Real.exp x ^ 2) Filter.atBot (nhds (1 + 0 ^ 2)) :=
      (Real.tendsto_exp_atBot.pow 2).const_add 1
    have hdiv :=
      (tendsto_const_nhds (x := (-8 : ℝ))).div hden (by norm_num : (1 + (0 : ℝ) ^ 2) ≠ 0)
    rwa [show (-8 : ℝ) / (1 + 0 ^ 2) = -8 by norm_num] at hdiv
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun x ↦ 1 + Real.exp x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp Real.tendsto_exp_atTop)
    exact tendsto_const_nhds.div_atTop hden
  have hint : MeasureTheory.Integrable (fun x : ℝ ↦ (deriv fkKink x) ^ 2) :=
    integrable_of_nonneg_hasDerivAt_of_tendsto hderiv
      (continuous_deriv_fkKink.pow 2) (fun x ↦ sq_nonneg _) hbot htop
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  norm_num

/-- Drive-projection integral
$\int_{-\infty}^{\infty} \gamma \, \phi_{FK}'(x) \, dx = 2\pi \gamma$ for the
Frenkel--Kontorova kink. -/
theorem fkKink_drive_projection (γ : ℝ) :
    ∫ x : ℝ, γ * deriv fkKink x = 2 * Real.pi * γ := by
  have h1 : ∫ x : ℝ, deriv fkKink x = 2 * Real.pi := by
    rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto
      (fun x ↦ (hasDerivAt_fkKink x).deriv ▸ hasDerivAt_fkKink x)
      integrable_deriv_fkKink fkKink_tendsto_atBot fkKink_tendsto_atTop]
    ring
  rw [MeasureTheory.integral_const_mul, h1]; ring

/-- Orthogonality $\int_{-\infty}^{\infty} \phi_{FK}''(x) \, \phi_{FK}'(x) \, dx = 0$
of the kink curvature mode to the Goldstone translational mode, ensuring the
$(\dot{x}_0)^2$ inertial term vanishes under collective-coordinate projection. -/
theorem fkKink_deriv_second_orth :
    ∫ x : ℝ, iteratedDeriv 2 fkKink x * deriv fkKink x = 0 := by
  let G : ℝ → ℝ := fun x ↦ (1 / 2) * (deriv fkKink x) ^ 2
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv fkKink) (iteratedDeriv 2 fkKink x) x := fun x ↦ by
    rw [fkKink_solves_sineGordon x]; exact hasDerivAt_deriv_fkKink x
  have hderivG : ∀ x : ℝ, HasDerivAt G (iteratedDeriv 2 fkKink x * deriv fkKink x) x := fun x ↦
    ((hd2 x).pow 2).const_mul (1 / 2 : ℝ) |>.congr_deriv (by ring)
  have hlim0 : ∀ l : Filter ℝ, Filter.Tendsto (deriv fkKink) l (nhds 0) →
      Filter.Tendsto G l (nhds 0) := fun l hl ↦ by
    have h0 := (hl.pow 2).const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * 0 ^ 2 = 0 by norm_num] at h0
  have hbot_d : Filter.Tendsto (deriv fkKink) Filter.atBot (nhds 0) := by
    rw [funext deriv_fkKink]
    have hdiv := (Real.tendsto_exp_atBot.const_mul 4).div
      ((Real.tendsto_exp_atBot.pow 2).const_add 1) (by norm_num : (1 + (0 : ℝ) ^ 2) ≠ 0)
    rwa [show 4 * (0 : ℝ) / (1 + 0 ^ 2) = 0 by norm_num] at hdiv
  have htop_d : Filter.Tendsto (deriv fkKink) Filter.atTop (nhds 0) := by
    have hrew : deriv fkKink = fun x : ℝ ↦ 4 / (Real.exp (-x) + Real.exp x) := funext fun x ↦ by
      rw [deriv_fkKink, Real.exp_neg]; field_simp [Real.exp_ne_zero x]
    rw [hrew]
    exact tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_mono
      (fun x ↦ le_add_of_nonneg_left (Real.exp_pos (-x)).le) Real.tendsto_exp_atTop)
  have hcont_g : Continuous (fun x : ℝ ↦ iteratedDeriv 2 fkKink x * deriv fkKink x) := by
    have heq : (fun x : ℝ ↦ iteratedDeriv 2 fkKink x * deriv fkKink x) =
        fun x : ℝ ↦ Real.sin (fkKink x) * deriv fkKink x :=
      funext fun x ↦ by rw [fkKink_solves_sineGordon x]
    rw [heq]
    exact (Real.continuous_sin.comp
      (continuous_const.mul (Real.continuous_arctan.comp Real.continuous_exp))).mul
      continuous_deriv_fkKink
  have hintG : MeasureTheory.Integrable
      (fun x : ℝ ↦ iteratedDeriv 2 fkKink x * deriv fkKink x) := by
    refine integrable_deriv_fkKink.mono' hcont_g.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, fkKink_solves_sineGordon x,
      abs_of_nonneg (deriv_fkKink_nonneg x)]
    exact mul_le_of_le_one_left (deriv_fkKink_nonneg x) (Real.abs_sin_le_one (fkKink x))
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderivG hintG
    (hlim0 _ hbot_d) (hlim0 _ htop_d)]
  ring

/-- Collective-coordinate trajectory $x_0(t) = -\frac{\pi}{8}\gamma t^2$ of the driven
Frenkel--Kontorova kink initially at rest ($x_0(0) = \dot{x}_0(0) = 0$) in the continuum
limit $h \to 0$. -/
theorem drivenFK_kink_trajectory {γ : ℝ} {x₀ : ℝ → ℝ} (hx0 : ContDiff ℝ 2 x₀)
    (heq : ∀ t : ℝ, -(∫ x : ℝ, (deriv fkKink x) ^ 2) * iteratedDeriv 2 x₀ t =
      ∫ x : ℝ, γ * deriv fkKink x)
    (h0 : x₀ 0 = 0) (hd0 : deriv x₀ 0 = 0) :
    ∀ t : ℝ, x₀ t = -(Real.pi / 8) * γ * t ^ 2 := by
  have hd2_eq : ∀ t : ℝ, iteratedDeriv 2 x₀ t = -(Real.pi / 4) * γ := fun t ↦ by
    have ht := heq t
    rw [fkKink_goldstoneNormSq, fkKink_drive_projection γ] at ht
    linarith
  have hx0_diff : Differentiable ℝ x₀ := hx0.differentiable (by norm_num)
  have hdx0_diff : Differentiable ℝ (deriv x₀) :=
    (contDiff_succ_iff_deriv.mp hx0).2.2.differentiable one_ne_zero
  have hdx0_eq : ∀ t : ℝ, deriv x₀ t = -(Real.pi / 4) * γ * t := by
    let g : ℝ → ℝ := fun t ↦ deriv x₀ t - (-(Real.pi / 4) * γ * t)
    have hg_diff : Differentiable ℝ g :=
      hdx0_diff.sub ((differentiable_id).const_mul (-(Real.pi / 4) * γ))
    have hg_deriv : ∀ t : ℝ, deriv g t = 0 := fun t ↦ by
      have hd1 : HasDerivAt (deriv x₀) (-(Real.pi / 4) * γ) t := by
        rw [← hd2_eq t, iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdx0_diff t).hasDerivAt
      have hd2 : HasDerivAt (fun τ ↦ -(Real.pi / 4) * γ * τ) (-(Real.pi / 4) * γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-(Real.pi / 4) * γ)
      exact ((hd1.sub hd2).congr_deriv (by ring)).deriv
    intro t
    have hgt := is_const_of_deriv_eq_zero hg_diff hg_deriv t 0
    simp only [g, hd0, mul_zero, sub_zero] at hgt
    linarith
  let q : ℝ → ℝ := fun t ↦ x₀ t - (-(Real.pi / 8) * γ * t ^ 2)
  have hq_diff : Differentiable ℝ q :=
    hx0_diff.sub (((differentiable_id).pow 2).const_mul (-(Real.pi / 8) * γ))
  have hq_deriv : ∀ t : ℝ, deriv q t = 0 := fun t ↦ by
    have hd1 : HasDerivAt x₀ (-(Real.pi / 4) * γ * t) t :=
      hdx0_eq t ▸ (hx0_diff t).hasDerivAt
    have hd2 : HasDerivAt (fun τ ↦ -(Real.pi / 8) * γ * τ ^ 2)
        (-(Real.pi / 8) * γ * (2 * t)) t := by
      simpa using ((hasDerivAt_id t).pow 2 |>.const_mul (-(Real.pi / 8) * γ))
    exact ((hd1.sub hd2).congr_deriv (by ring)).deriv
  intro t
  have hqt := is_const_of_deriv_eq_zero hq_diff hq_deriv t 0
  simp only [q, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at hqt
  linarith

end Papers.arxiv_2512_22276
