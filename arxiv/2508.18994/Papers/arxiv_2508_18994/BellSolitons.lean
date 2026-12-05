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

public import Papers.arxiv_2508_18994.ClassicalSolitons
public import PaperLib.Analysis.PDE.DispersiveSolitaryModulation.SolitaryProfile
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Jacobi `cn` Bell Solitons and the Rosenau–Hyman `K(2, 2)` Compacton

Formalizes Section 3 (Part 2, Eqs. 37–42) and Section 4 (Eq. 43) of `arXiv:2508.18994v1`: the
Salas–Castillo–Pinzon Jacobi `cn` solution of the Duffing oscillator, the resulting `cn` and
`sech` bell-type solitons of the generalized mKdV and cubic NLS equations (including the sharp
repair `η = λ / 2 - c^2 / 4` in Eq. 42 and the `λ = 2` bridge to `TauCeti.nlsTravelingSoliton`),
and the Rosenau–Hyman `K(2, 2)` compacton with global `C^1`/`C^3` classical regularity.

## Main declarations

* `Papers.arxiv_2508_18994.deriv_deriv_jacobiCnExt`, `contDiff_jacobiCnExt`: second-order
  Duffing ODE and arbitrary-order smoothness of `TauCeti.Real.jacobiCnExt` for all real moduli.
* `Papers.arxiv_2508_18994.duffingCnProfile`, `duffingCnProfile_satisfies_ode`:
  Salas–Castillo–Pinzon Jacobi `cn` solution of `q'' + κ₁ q + κ₃ q^3 = 0` (Eqs. 37–38).
* `Papers.arxiv_2508_18994.genMkdvCnProfile`, `genMkdvCn_isGenMKdVSolution`,
  `genMkdvBellProfile`, `genMkdvBell_isGenMKdVSolution`: generalized mKdV `cn` travelling wave
  and `sech` bell soliton (Eqs. 39–40).
* `Papers.arxiv_2508_18994.nlsCnProfile`, `nlsCn_isNLSSolution`, `nlsBellProfile`,
  `nlsBell_isNLSSolution`, `nlsModulatedTravellingWave_nlsBellProfile_two_eq_nlsTravelingSoliton`,
  `nlsBell_two_isNLSSolution`: cubic NLS `cn` travelling wave, repaired `sech` bell soliton, and
  `λ = 2` bridge to `TauCeti.nlsTravelingSoliton` (Eqs. 41–42).
* `Papers.arxiv_2508_18994.compactonK22`, `compactonK22_isRosenauHymanSolution`: compactly
  supported classical solution of the Rosenau–Hyman `K(2, 2)` equation (Eq. 43).

## Source correspondence

* `integrable.tex` (`arXiv:2508.18994v1`):
  - Eqs. (37)–(38) (`lines 224, 228`): `duffingCnProfile`, `duffingCnProfile_zero`,
    `deriv_duffingCnProfile_zero`, `duffingCnProfile_satisfies_ode`.
  - Eqs. (39)–(40) (`lines 232, 236`): `genMkdvCnProfile`, `genMkdvCn_isGenMKdVSolution`,
    `genMkdvBellProfile`, `genMkdvCnProfile_of_eq_two_mul`, `genMkdvBell_isGenMKdVSolution`.
  - Eqs. (41)–(42) (`lines 241, 245`): `nlsCnProfile`, `nlsCn_isNLSSolution`, `nlsBellProfile`,
    `nlsCnProfile_eq_nlsBellProfile`, `nlsBell_isNLSSolution`, `nlsBell_two_isNLSSolution`.
  - Eq. (43) (`line 261`): `compactonK22`, `compactonK22_nonneg`,
    `compactonK22_eq_zero_of_lt_abs`, `compactonK22_isRosenauHymanSolution`.
-/

public section

namespace Papers.arxiv_2508_18994

open Filter Topology Set

/-! ### Universal Duffing ODE and smoothness for `jacobiCnExt` -/

/-- Second derivative of `TauCeti.Real.jacobiCnExt k` for every real modulus `k : ℝ`:
`cn'' = -(1 - 2 k^2) cn - 2 k^2 cn^3`. -/
theorem deriv_deriv_jacobiCnExt (k u : ℝ) :
    deriv (deriv (TauCeti.Real.jacobiCnExt k)) u =
      -(1 - 2 * k ^ 2) * TauCeti.Real.jacobiCnExt k u -
        2 * k ^ 2 * TauCeti.Real.jacobiCnExt k u ^ 3 := by
  have hd1 : deriv (TauCeti.Real.jacobiCnExt k) =
      fun v ↦ -TauCeti.Real.jacobiSnExt k v * TauCeti.Real.jacobiDnExt k v :=
    funext fun v ↦ (TauCeti.Real.hasDerivAt_jacobiCnExt k v).deriv
  have hd2 := (TauCeti.Real.hasDerivAt_jacobiSnExt k u).neg.fun_mul
    (TauCeti.Real.hasDerivAt_jacobiDnExt k u)
  rw [hd1]
  change deriv (fun v ↦ (-TauCeti.Real.jacobiSnExt k) v * TauCeti.Real.jacobiDnExt k v) u = _
  rw [hd2.deriv]
  simp only [Pi.neg_apply]
  have h1 := TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq k u
  have h2 := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u
  linear_combination
    2 * k ^ 2 * TauCeti.Real.jacobiCnExt k u * h1 - TauCeti.Real.jacobiCnExt k u * h2

/-- Arbitrary-order smoothness of `TauCeti.Real.jacobiCnExt k` on `ℝ` for every real modulus
`k : ℝ`. -/
theorem contDiff_jacobiCnExt (k : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (TauCeti.Real.jacobiCnExt k) :=
  (TauCeti.Real.analyticOnNhd_jacobiCnExt k).contDiff.of_le le_top

/-! ### Salas–Castillo–Pinzon Duffing `cn` solution (Eqs. 37–38) -/

/-- Salas–Castillo–Pinzon Jacobi `cn` solution
`q(t) = q₀ cn(√(κ₁ + κ₃ q₀^2) t, √(κ₃ q₀^2 / (2 (κ₁ + κ₃ q₀^2))))`
of `q'' + κ₁ q + κ₃ q^3 = 0` with `q(0) = q₀`, `q'(0) = 0` (Eq. 38). -/
noncomputable def duffingCnProfile (κ₁ κ₃ q₀ t : ℝ) : ℝ :=
  q₀ * TauCeti.Real.jacobiCnExt (Real.sqrt (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2))))
    (Real.sqrt (κ₁ + κ₃ * q₀ ^ 2) * t)

/-- Function-level definitional equation for `duffingCnProfile`. -/
theorem duffingCnProfile_def (κ₁ κ₃ q₀ : ℝ) :
    duffingCnProfile κ₁ κ₃ q₀ = fun t ↦
      q₀ * TauCeti.Real.jacobiCnExt (Real.sqrt (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2))))
        (Real.sqrt (κ₁ + κ₃ * q₀ ^ 2) * t) := by rfl

/-- Pointwise definitional equation for `duffingCnProfile`. -/
theorem duffingCnProfile_apply (κ₁ κ₃ q₀ t : ℝ) :
    duffingCnProfile κ₁ κ₃ q₀ t =
      q₀ * TauCeti.Real.jacobiCnExt (Real.sqrt (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2))))
        (Real.sqrt (κ₁ + κ₃ * q₀ ^ 2) * t) := by rfl

/-- Initial value `duffingCnProfile κ₁ κ₃ q₀ 0 = q₀` (Eq. 38). -/
@[simp]
theorem duffingCnProfile_zero (κ₁ κ₃ q₀ : ℝ) : duffingCnProfile κ₁ κ₃ q₀ 0 = q₀ := by
  simp [duffingCnProfile_apply]

/-- Initial velocity `deriv (duffingCnProfile κ₁ κ₃ q₀) 0 = 0` (Eq. 38). -/
@[simp]
theorem deriv_duffingCnProfile_zero (κ₁ κ₃ q₀ : ℝ) :
    deriv (duffingCnProfile κ₁ κ₃ q₀) 0 = 0 := by
  set k := Real.sqrt (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2)))
  set ω := Real.sqrt (κ₁ + κ₃ * q₀ ^ 2)
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
  have hcomp := ((TauCeti.Real.hasDerivAt_jacobiCnExt k (ω * 0)).comp 0 hlin).const_mul q₀
  simpa [duffingCnProfile_def, TauCeti.Real.jacobiSnExt_zero] using hcomp.deriv

/-- Smoothness of `duffingCnProfile κ₁ κ₃ q₀` for all parameters. -/
theorem contDiff_duffingCnProfile (κ₁ κ₃ q₀ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (duffingCnProfile κ₁ κ₃ q₀) := by
  rw [duffingCnProfile_def]
  exact contDiff_const.mul ((contDiff_jacobiCnExt _).comp (contDiff_const.mul contDiff_id))

/-- `duffingCnProfile κ₁ κ₃ q₀` solves the Duffing ODE `q'' + κ₁ q + κ₃ q^3 = 0` (Eq. 37)
whenever `0 ≤ κ₃` and `0 < κ₁ + κ₃ q₀^2`. -/
theorem duffingCnProfile_satisfies_ode {κ₁ κ₃ q₀ : ℝ} (hκ₃ : 0 ≤ κ₃)
    (hpos : 0 < κ₁ + κ₃ * q₀ ^ 2) (t : ℝ) :
    deriv (deriv (duffingCnProfile κ₁ κ₃ q₀)) t + κ₁ * duffingCnProfile κ₁ κ₃ q₀ t +
      κ₃ * duffingCnProfile κ₁ κ₃ q₀ t ^ 3 = 0 := by
  rcases eq_or_ne q₀ 0 with rfl | _
  · have hzero : duffingCnProfile κ₁ κ₃ 0 = fun _ ↦ 0 := by
      ext s; simp [duffingCnProfile_apply]
    simp [hzero]
  · set k := Real.sqrt (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2)))
    set ω := Real.sqrt (κ₁ + κ₃ * q₀ ^ 2)
    have hlin : ∀ s, HasDerivAt (fun r : ℝ ↦ ω * r) ω s := fun s ↦ by
      simpa using (hasDerivAt_id s).const_mul ω
    have hd1 : deriv (duffingCnProfile κ₁ κ₃ q₀) =
        fun s ↦ q₀ * ω * deriv (TauCeti.Real.jacobiCnExt k) (ω * s) := by
      ext s
      have h1 : HasDerivAt (fun r : ℝ ↦ q₀ * TauCeti.Real.jacobiCnExt k (ω * r))
          (q₀ * (ω * (-TauCeti.Real.jacobiSnExt k (ω * s) *
            TauCeti.Real.jacobiDnExt k (ω * s)))) s := by
        simpa [smul_eq_mul] using
          ((TauCeti.Real.hasDerivAt_jacobiCnExt k (ω * s)).scomp s (hlin s)).const_mul q₀
      rw [duffingCnProfile_def]
      change deriv (fun r ↦ q₀ * TauCeti.Real.jacobiCnExt k (ω * r)) s = _
      rw [h1.deriv, (TauCeti.Real.hasDerivAt_jacobiCnExt k (ω * s)).deriv]
      ring
    have hcn1 : ContDiff ℝ 1 (deriv (TauCeti.Real.jacobiCnExt k)) :=
      (contDiff_jacobiCnExt k (n := (1 : WithTop ℕ∞) + 1)).deriv'
    have hd2_cn : HasDerivAt (deriv (TauCeti.Real.jacobiCnExt k))
        (deriv (deriv (TauCeti.Real.jacobiCnExt k)) (ω * t)) (ω * t) :=
      (hcn1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (deriv (duffingCnProfile κ₁ κ₃ q₀))
        (q₀ * ω ^ 2 * deriv (deriv (TauCeti.Real.jacobiCnExt k)) (ω * t)) t := by
      rw [hd1]
      exact ((hd2_cn.scomp t (hlin t)).const_mul (q₀ * ω)).congr_deriv
        (by simp [smul_eq_mul]; ring)
    rw [hd2.deriv, deriv_deriv_jacobiCnExt, duffingCnProfile_apply]
    have hω_sq : ω ^ 2 = κ₁ + κ₃ * q₀ ^ 2 := Real.sq_sqrt hpos.le
    have hk_sq : k ^ 2 = κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2)) := Real.sq_sqrt (by positivity)
    have hk2 : 2 * k ^ 2 * ω ^ 2 = κ₃ * q₀ ^ 2 := by
      rw [hk_sq, hω_sq]
      have hden : 2 * (κ₁ + κ₃ * q₀ ^ 2) ≠ 0 := (mul_pos two_pos hpos).ne'
      calc
        2 * (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2))) * (κ₁ + κ₃ * q₀ ^ 2) =
            κ₃ * q₀ ^ 2 * (2 * (κ₁ + κ₃ * q₀ ^ 2) / (2 * (κ₁ + κ₃ * q₀ ^ 2))) := by ring
        _ = κ₃ * q₀ ^ 2 := by rw [div_self hden, mul_one]
    linear_combination -q₀ * TauCeti.Real.jacobiCnExt k (ω * t) * (hω_sq - hk2) -
      q₀ * TauCeti.Real.jacobiCnExt k (ω * t) ^ 3 * hk2

/-! ### Generalized mKdV `cn` travelling wave and bell soliton (Eqs. 39–40) -/

/-- Jacobi `cn` travelling-wave profile `f_g(ξ) = cn(√(b - a) ξ, √(b / (2 (b - a))))`
of the generalized mKdV Duffing equation `f_g'' - a f_g + b f_g^3 = 0` (Eq. 39). -/
noncomputable def genMkdvCnProfile (a b ξ : ℝ) : ℝ :=
  duffingCnProfile (-a) b 1 ξ

/-- Function-level definitional equation for `genMkdvCnProfile`. -/
theorem genMkdvCnProfile_def (a b : ℝ) :
    genMkdvCnProfile a b = duffingCnProfile (-a) b 1 := by rfl

/-- Pointwise definitional equation for `genMkdvCnProfile`. -/
theorem genMkdvCnProfile_apply (a b ξ : ℝ) :
    genMkdvCnProfile a b ξ = duffingCnProfile (-a) b 1 ξ := by rfl

/-- Initial value `genMkdvCnProfile a b 0 = 1` (line 234). -/
@[simp]
theorem genMkdvCnProfile_zero (a b : ℝ) : genMkdvCnProfile a b 0 = 1 :=
  duffingCnProfile_zero (-a) b 1

/-- Corrected initial slope `deriv (genMkdvCnProfile a b) 0 = 0` (correcting line 234). -/
@[simp]
theorem deriv_genMkdvCnProfile_zero (a b : ℝ) : deriv (genMkdvCnProfile a b) 0 = 0 :=
  deriv_duffingCnProfile_zero (-a) b 1

/-- Smoothness of `genMkdvCnProfile a b` for all `a b : ℝ`. -/
theorem contDiff_genMkdvCnProfile (a b : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (genMkdvCnProfile a b) :=
  contDiff_duffingCnProfile (-a) b 1

/-- `genMkdvCnProfile a b` solves `f_g'' - a f_g + b f_g^3 = 0` (Eq. 21) for `0 ≤ b`, `a < b`. -/
theorem genMkdvCnProfile_satisfies_duffingODE {a b : ℝ} (hb : 0 ≤ b) (hab : a < b) (ξ : ℝ) :
    deriv (deriv (genMkdvCnProfile a b)) ξ - a * genMkdvCnProfile a b ξ +
      b * genMkdvCnProfile a b ξ ^ 3 = 0 := by
  have h := duffingCnProfile_satisfies_ode hb (by linarith : 0 < -a + b * (1 : ℝ) ^ 2) ξ
  rw [← genMkdvCnProfile_def] at h
  linarith

/-- The Jacobi `cn` travelling wave `φ(x, t) = f_g(x - c t)` (Eq. 39) solves the generalized
mKdV equation `φ_t + α φ^2 φ_x + β φ_{3x} = 0` (Eq. 9) whenever `β ≠ 0`, `0 ≤ α / (3 β)`, and
`c / β < α / (3 β)`. -/
theorem genMkdvCn_isGenMKdVSolution {α β c : ℝ} (hβ : β ≠ 0) (hb : 0 ≤ α / (3 * β))
    (hab : c / β < α / (3 * β)) :
    IsGenMKdVSolution α β (travellingWave (genMkdvCnProfile (c / β) (α / (3 * β))) c) :=
  isGenMKdVSolution_travellingWave_of_duffingODE (contDiff_genMkdvCnProfile _ _) hβ
    (genMkdvCnProfile_satisfies_duffingODE hb hab)

/-- Generalized mKdV bell soliton profile `f_g(ξ) = sech(√a ξ)` (Eq. 40, with `a = c / β`). -/
noncomputable def genMkdvBellProfile (a ξ : ℝ) : ℝ :=
  (Real.cosh (Real.sqrt a * ξ))⁻¹

/-- Function-level definitional equation for `genMkdvBellProfile`. -/
theorem genMkdvBellProfile_def (a : ℝ) :
    genMkdvBellProfile a = fun ξ ↦ (Real.cosh (Real.sqrt a * ξ))⁻¹ := by rfl

/-- Pointwise definitional equation for `genMkdvBellProfile`. -/
theorem genMkdvBellProfile_apply (a ξ : ℝ) :
    genMkdvBellProfile a ξ = (Real.cosh (Real.sqrt a * ξ))⁻¹ := by rfl

/-- Evenness of `genMkdvBellProfile`. -/
@[simp]
theorem genMkdvBellProfile_neg (a ξ : ℝ) :
    genMkdvBellProfile a (-ξ) = genMkdvBellProfile a ξ := by
  simp [genMkdvBellProfile_apply, Real.cosh_neg]

/-- Value of `genMkdvBellProfile` at `0`. -/
@[simp]
theorem genMkdvBellProfile_zero (a : ℝ) : genMkdvBellProfile a 0 = 1 := by
  simp [genMkdvBellProfile_apply]

/-- Smoothness of `genMkdvBellProfile a` for all `a : ℝ`. -/
theorem contDiff_genMkdvBellProfile (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (genMkdvBellProfile a) := by
  rw [genMkdvBellProfile_def]
  exact (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv
    fun _ ↦ (Real.cosh_pos _).ne'

/-- When `b = 2 a` with `0 < a`, `genMkdvCnProfile a (2 * a)` reduces to the hyperbolic secant
bell soliton `genMkdvBellProfile a` (Eq. 40). -/
theorem genMkdvCnProfile_of_eq_two_mul {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    genMkdvCnProfile a (2 * a) ξ = genMkdvBellProfile a ξ := by
  rw [genMkdvCnProfile_apply, duffingCnProfile_apply, genMkdvBellProfile_apply]
  have hmod : (2 * a) * (1 : ℝ) ^ 2 / (2 * (-a + (2 * a) * (1 : ℝ) ^ 2)) = 1 := by
    field_simp [ha.ne']; ring
  rw [hmod, Real.sqrt_one, show -a + (2 * a) * (1 : ℝ) ^ 2 = a by ring,
    TauCeti.Real.jacobiCnExt_one_modulus]
  simp

/-- The generalized mKdV bell soliton `φ(x, t) = sech(√(c / β) (x - c t))` (Eq. 40) solves
`φ_t + α φ^2 φ_x + β φ_{3x} = 0` (Eq. 9) whenever `α = 6 c`, `β ≠ 0`, and `0 < c / β`. -/
theorem genMkdvBell_isGenMKdVSolution {α β c : ℝ} (hα : α = 6 * c) (hβ : β ≠ 0)
    (hcβ : 0 < c / β) :
    IsGenMKdVSolution α β (travellingWave (genMkdvBellProfile (c / β)) c) := by
  subst hα
  have h2 : (6 * c) / (3 * β) = 2 * (c / β) := by field_simp [hβ]; ring
  have hcn := genMkdvCn_isGenMKdVSolution (α := 6 * c) (β := β) (c := c) hβ
    (by rw [h2]; linarith) (by rw [h2]; linarith)
  have hfun : genMkdvCnProfile (c / β) ((6 * c) / (3 * β)) = genMkdvBellProfile (c / β) := by
    ext ξ; rw [h2, genMkdvCnProfile_of_eq_two_mul hcβ]
  rwa [hfun] at hcn

/-- Spatial localization of `genMkdvBellProfile a` as `ξ → +∞` for `0 < a`. -/
theorem tendsto_genMkdvBellProfile_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (genMkdvBellProfile a) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atTop.comp
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr ha)))

/-- Spatial localization of `genMkdvBellProfile a` as `ξ → -∞` for `0 < a`. -/
theorem tendsto_genMkdvBellProfile_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (genMkdvBellProfile a) atBot (nhds 0) := by
  simpa [Function.comp_def, genMkdvBellProfile_neg] using
    (tendsto_genMkdvBellProfile_atTop ha).comp tendsto_neg_atBot_atTop

/-! ### Cubic NLS `cn` travelling wave and repaired bell soliton (Eqs. 41–42) -/

/-- Jacobi `cn` envelope `ν(ξ) = cn(ξ √(λ - η - c^2 / 4), √(λ / (2 (λ - η - c^2 / 4))))`
for the cubic NLS equation (Eq. 41). -/
noncomputable def nlsCnProfile (lam c η ξ : ℝ) : ℝ :=
  genMkdvCnProfile (η + c ^ 2 / 4) lam ξ

/-- Function-level definitional equation for `nlsCnProfile`. -/
theorem nlsCnProfile_def (lam c η : ℝ) :
    nlsCnProfile lam c η = genMkdvCnProfile (η + c ^ 2 / 4) lam := by rfl

/-- Pointwise definitional equation for `nlsCnProfile`. -/
theorem nlsCnProfile_apply (lam c η ξ : ℝ) :
    nlsCnProfile lam c η ξ = genMkdvCnProfile (η + c ^ 2 / 4) lam ξ := by rfl

/-- Smoothness of `nlsCnProfile lam c η`. -/
theorem contDiff_nlsCnProfile (lam c η : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nlsCnProfile lam c η) :=
  contDiff_genMkdvCnProfile (η + c ^ 2 / 4) lam

/-- `nlsCnProfile lam c η` solves the NLS reduced ODE `ν'' - (η + c^2 / 4) ν + λ ν^3 = 0`
(Eq. 32) whenever `0 ≤ lam` and `0 < lam - η - c^2 / 4`. -/
theorem nlsCnProfile_satisfies_duffingODE {lam c η : ℝ} (hlam : 0 ≤ lam)
    (hpos : 0 < lam - η - c ^ 2 / 4) (ξ : ℝ) :
    deriv (deriv (nlsCnProfile lam c η)) ξ - (η + c ^ 2 / 4) * nlsCnProfile lam c η ξ +
      lam * nlsCnProfile lam c η ξ ^ 3 = 0 :=
  genMkdvCnProfile_satisfies_duffingODE hlam (by linarith) ξ

/-- The Jacobi `cn` modulated wave `u(x, t) = exp(i (c x / 2 + η t)) nlsCnProfile(x - c t)`
(Eq. 41) solves the cubic NLS equation `i u_t + u_{xx} + λ |u|^2 u = 0` (Eq. 6) whenever
`0 ≤ lam` and `0 < lam - η - c^2 / 4`. -/
theorem nlsCn_isNLSSolution {lam c η : ℝ} (hlam : 0 ≤ lam) (hpos : 0 < lam - η - c ^ 2 / 4) :
    IsNLSSolution lam (nlsModulatedTravellingWave c η (nlsCnProfile lam c η)) :=
  isNLSSolution_modulatedTravellingWave_of_duffingODE (contDiff_nlsCnProfile lam c η) lam c η
    (nlsCnProfile_satisfies_duffingODE hlam hpos)

/-- Bell-type NLS soliton envelope `ν(ξ) = sech(√(λ / 2) ξ)` (Eq. 42). -/
noncomputable def nlsBellProfile (lam ξ : ℝ) : ℝ :=
  (Real.cosh (Real.sqrt (lam / 2) * ξ))⁻¹

/-- Function-level definitional equation for `nlsBellProfile`. -/
theorem nlsBellProfile_def (lam : ℝ) :
    nlsBellProfile lam = fun ξ ↦ (Real.cosh (Real.sqrt (lam / 2) * ξ))⁻¹ := by rfl

/-- Pointwise definitional equation for `nlsBellProfile`. -/
theorem nlsBellProfile_apply (lam ξ : ℝ) :
    nlsBellProfile lam ξ = (Real.cosh (Real.sqrt (lam / 2) * ξ))⁻¹ := by rfl

/-- Evenness of `nlsBellProfile`. -/
@[simp]
theorem nlsBellProfile_neg (lam ξ : ℝ) : nlsBellProfile lam (-ξ) = nlsBellProfile lam ξ := by
  simp [nlsBellProfile_apply, Real.cosh_neg]

/-- Value of `nlsBellProfile` at `0`. -/
@[simp]
theorem nlsBellProfile_zero (lam : ℝ) : nlsBellProfile lam 0 = 1 := by
  simp [nlsBellProfile_apply]

/-- Smoothness of `nlsBellProfile lam`. -/
theorem contDiff_nlsBellProfile (lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nlsBellProfile lam) := by
  rw [nlsBellProfile_def]
  exact (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv
    fun _ ↦ (Real.cosh_pos _).ne'

/-- Sharp repair of Eq. (42): under the exact frequency shift `η = λ / 2 - c^2 / 4` (for
`0 < λ`), `nlsCnProfile lam c (lam / 2 - c^2 / 4) ξ` coincides with `nlsBellProfile lam ξ`. -/
theorem nlsCnProfile_eq_nlsBellProfile {lam : ℝ} (hlam : 0 < lam) (c ξ : ℝ) :
    nlsCnProfile lam c (lam / 2 - c ^ 2 / 4) ξ = nlsBellProfile lam ξ := by
  have h := genMkdvCnProfile_of_eq_two_mul (a := lam / 2) (by positivity) ξ
  rw [show (2 * (lam / 2) : ℝ) = lam by ring] at h
  rw [nlsCnProfile_apply, nlsBellProfile_apply,
    show lam / 2 - c ^ 2 / 4 + c ^ 2 / 4 = lam / 2 by ring, h, genMkdvBellProfile_apply]

/-- Under the sharp parameter relation `η = λ / 2 - c^2 / 4` (for `0 < λ`), the modulated bell
soliton `u(x, t) = exp(i (c x / 2 + η t)) sech(√(λ / 2) (x - c t))` solves the cubic NLS
equation (Eq. 6). -/
theorem nlsBell_isNLSSolution {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    IsNLSSolution lam
      (nlsModulatedTravellingWave c (lam / 2 - c ^ 2 / 4) (nlsBellProfile lam)) := by
  have hcn := nlsCn_isNLSSolution (lam := lam) (c := c) (η := lam / 2 - c ^ 2 / 4)
    hlam.le (by linarith)
  rwa [show nlsCnProfile lam c (lam / 2 - c ^ 2 / 4) = nlsBellProfile lam from
    funext (nlsCnProfile_eq_nlsBellProfile hlam c)] at hcn

/-- Exact bridge at `λ = 2` relating the modulated bell soliton
`nlsModulatedTravellingWave c (1 - c^2 / 4) (nlsBellProfile 2)` (Eq. 42) to canonical
`PaperLib.PDE.nlsTravelingSoliton 1 (c / 2) 0 0`. -/
theorem nlsModulatedTravellingWave_nlsBellProfile_two_eq_nlsTravelingSoliton (c x t : ℝ) :
    nlsModulatedTravellingWave c (1 - c ^ 2 / 4) (nlsBellProfile 2) x t =
      PaperLib.PDE.nlsTravelingSoliton 1 (c / 2) 0 0 t x := by
  rw [nlsModulatedTravellingWave_apply, nlsBellProfile_apply,
    PaperLib.PDE.nlsTravelingSoliton_def]
  dsimp only
  rw [PaperLib.PDE.nlsStandingProfile_of_pos zero_lt_one]
  have harg1 : x - 0 - 2 * (c / 2) * t = x - c * t := by ring
  have harg2 : (c / 2) * x + (1 - (c / 2) ^ 2) * t + 0 = c * x / 2 + (1 - c ^ 2 / 4) * t := by
    ring
  have hsqrt2 : Real.sqrt (2 / 2) = 1 := by norm_num
  rw [harg1, harg2, Real.sqrt_one, one_mul, hsqrt2, one_mul]
  ring

/-- At `λ = 2`, the NLS bell soliton `nlsBellProfile 2` solves `IsNLSSolution 2` directly from
canonical `TauCeti.isNLSSolution_nlsTravelingSoliton`. -/
theorem nlsBell_two_isNLSSolution (c : ℝ) :
    IsNLSSolution 2 (nlsModulatedTravellingWave c (1 - c ^ 2 / 4) (nlsBellProfile 2)) := by
  rw [isNLSSolution_def]
  have hfun : (fun t x ↦ nlsModulatedTravellingWave c (1 - c ^ 2 / 4) (nlsBellProfile 2) x t) =
      PaperLib.PDE.nlsTravelingSoliton 1 (c / 2) 0 0 := by
    ext t x
    exact nlsModulatedTravellingWave_nlsBellProfile_two_eq_nlsTravelingSoliton c x t
  rw [hfun]
  exact PaperLib.PDE.isNLSSolution_nlsTravelingSoliton 1 (c / 2) 0 0

/-- Spatial localization of `nlsBellProfile lam` as `ξ → +∞` for `0 < lam`. -/
theorem tendsto_nlsBellProfile_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (nlsBellProfile lam) atTop (nhds 0) :=
  tendsto_genMkdvBellProfile_atTop (div_pos hlam (by norm_num))

/-- Spatial localization of `nlsBellProfile lam` as `ξ → -∞` for `0 < lam`. -/
theorem tendsto_nlsBellProfile_atBot {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (nlsBellProfile lam) atBot (nhds 0) :=
  tendsto_genMkdvBellProfile_atBot (div_pos hlam (by norm_num))

/-! ### Rosenau–Hyman `K(2, 2)` compacton (Section 4, Eq. 43) -/

/-- Rosenau–Hyman `K(2, 2)` compacton profile
`f(ξ) = (4 c / 3) cos^2(ξ / 4)` on `|ξ| ≤ 2 π` and `0` for `|ξ| > 2 π` (Eq. 43). -/
noncomputable def compactonK22 (c ξ : ℝ) : ℝ :=
  if |ξ| ≤ 2 * Real.pi then (4 * c / 3) * Real.cos (ξ / 4) ^ 2 else 0

/-- Function-level definitional equation for `compactonK22`. -/
theorem compactonK22_def (c : ℝ) :
    compactonK22 c =
      fun ξ ↦ if |ξ| ≤ 2 * Real.pi then (4 * c / 3) * Real.cos (ξ / 4) ^ 2 else 0 := by rfl

/-- Pointwise definitional equation for `compactonK22`. -/
theorem compactonK22_apply (c ξ : ℝ) :
    compactonK22 c ξ =
      if |ξ| ≤ 2 * Real.pi then (4 * c / 3) * Real.cos (ξ / 4) ^ 2 else 0 := by rfl

/-- Nonnegativity of `compactonK22 c` for nonnegative wave speeds `0 ≤ c`. -/
theorem compactonK22_nonneg {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) : 0 ≤ compactonK22 c ξ := by
  rw [compactonK22_apply]
  split_ifs <;> positivity

/-- Compact support property: `compactonK22 c ξ = 0` for `2 π < |ξ|`. -/
theorem compactonK22_eq_zero_of_lt_abs {c ξ : ℝ} (hξ : 2 * Real.pi < |ξ|) :
    compactonK22 c ξ = 0 := by
  rw [compactonK22_apply]
  split_ifs with hle
  · linarith
  · rfl

private lemma hasDerivAt_zero_of_bound_sq {F : ℝ → ℝ} {x₀ C : ℝ} (hF0 : F x₀ = 0)
    (hbound : ∀ x : ℝ, |F x| ≤ C * (x - x₀) ^ 2) :
    HasDerivAt F 0 x₀ := by
  rw [hasDerivAt_iff_tendsto]
  have hle : ∀ x : ℝ, ‖x - x₀‖⁻¹ * ‖F x - F x₀ - (x - x₀) • (0 : ℝ)‖ ≤ C * |x - x₀| := by
    intro x
    simp only [smul_zero, sub_zero, hF0, Real.norm_eq_abs]
    rcases eq_or_ne x x₀ with rfl | hx
    · simp
    · have hpos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hx)
      calc
        |x - x₀|⁻¹ * |F x| ≤ |x - x₀|⁻¹ * (C * (x - x₀) ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hpos.le)
        _ = |x - x₀|⁻¹ * (C * |x - x₀| ^ 2) := by rw [sq_abs]
        _ = C * |x - x₀| := by field_simp [hpos.ne']
  have hlim : Tendsto (fun x : ℝ ↦ C * |x - x₀|) (𝓝 x₀) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun x : ℝ ↦ C * |x - x₀|).tendsto x₀
  exact squeeze_zero (fun _ ↦ by positivity) hle hlim

private lemma compacton_cos_quarter_abs_le {x₀ : ℝ}
    (hx₀ : x₀ = 2 * Real.pi ∨ x₀ = -(2 * Real.pi)) (ξ : ℝ) :
    |Real.cos (ξ / 4)| ≤ |(ξ - x₀) / 4| := by
  have hsin : |Real.cos (ξ / 4)| = |Real.sin ((ξ - x₀) / 4)| := by
    rcases hx₀ with rfl | rfl
    · rw [show ξ / 4 = (ξ - 2 * Real.pi) / 4 + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
        abs_neg]
    · rw [show ξ / 4 = (ξ - -(2 * Real.pi)) / 4 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  rw [hsin]; exact Real.abs_sin_le_abs

private lemma hasDerivAt_piecewise_compacton {F G G' : ℝ → ℝ} {c_bound : ℝ}
    (hF_def : ∀ ξ, F ξ = if |ξ| ≤ 2 * Real.pi then G ξ else 0)
    (hG_diff : ∀ ξ, HasDerivAt G (G' ξ) ξ)
    (hG_bd : ∀ x₀, x₀ = 2 * Real.pi ∨ x₀ = -(2 * Real.pi) → G x₀ = 0 ∧
      ∀ ξ, |F ξ| ≤ c_bound * (ξ - x₀) ^ 2)
    (hG'_bd : ∀ x₀, x₀ = 2 * Real.pi ∨ x₀ = -(2 * Real.pi) → G' x₀ = 0) :
    ∀ ξ, HasDerivAt F (if |ξ| ≤ 2 * Real.pi then G' ξ else 0) ξ := by
  intro ξ
  rcases lt_trichotomy |ξ| (2 * Real.pi) with hlt | heq | hgt
  · have hnhd : ∀ᶠ y in 𝓝 ξ, F y = G y := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy
      rw [hF_def y]; split_ifs <;> [rfl; linarith]
    have hd := (hG_diff ξ).congr_of_eventuallyEq hnhd
    rwa [show (if |ξ| ≤ 2 * Real.pi then G' ξ else 0) = G' ξ by split_ifs <;> [rfl; linarith]]
  · have hbd : ξ = 2 * Real.pi ∨ ξ = -(2 * Real.pi) := by
      rcases le_or_gt 0 ξ with hξ | hξ
      · exact Or.inl (by linarith [abs_of_nonneg hξ])
      · exact Or.inr (by linarith [abs_of_neg hξ])
    have hF0 : F ξ = 0 := by rw [hF_def]; split_ifs; exacts [(hG_bd ξ hbd).1, rfl]
    have hd := hasDerivAt_zero_of_bound_sq hF0 (hG_bd ξ hbd).2
    rwa [show (if |ξ| ≤ 2 * Real.pi then G' ξ else 0) = 0 by
      split_ifs; exacts [hG'_bd ξ hbd, rfl]]
  · have hnhd : ∀ᶠ y in 𝓝 ξ, F y = 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
      rw [hF_def y]; split_ifs <;> [linarith; rfl]
    have hd := (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hnhd
    rwa [show (if |ξ| ≤ 2 * Real.pi then G' ξ else 0) = 0 by split_ifs <;> [linarith; rfl]]

/-- For `0 ≤ c`, the travelling wave `u(x, t) = compactonK22 c (x - c t)` solves the
Rosenau–Hyman `K(2, 2)` equation `u_t + (u^2)_x + (u^2)_{xxx} = 0` globally on `ℝ × ℝ`
(Eq. 43), including temporal differentiability and spatial `C^3` regularity of `u^2`. -/
theorem compactonK22_isRosenauHymanSolution {c : ℝ} (hc : 0 ≤ c) :
    IsRosenauHymanSolution 2 2 (travellingWave (compactonK22 c) c) := by
  rw [isRosenauHymanSolution_iff]
  set f := compactonK22 c
  set f_in : ℝ → ℝ := fun ξ ↦ (4 * c / 3) * Real.cos (ξ / 4) ^ 2
  set f₁_in : ℝ → ℝ := fun ξ ↦ -(c / 3) * Real.sin (ξ / 2)
  set f₁ : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ 2 * Real.pi then f₁_in ξ else 0
  set g : ℝ → ℝ := fun ξ ↦ f ξ ^ 2
  set g_in : ℝ → ℝ := fun ξ ↦
    2 * c ^ 2 / 3 + 8 * c ^ 2 / 9 * Real.cos (ξ / 2) + 2 * c ^ 2 / 9 * Real.cos ξ
  set g₁_in : ℝ → ℝ := fun ξ ↦ -(4 * c ^ 2 / 9) * Real.sin (ξ / 2) - 2 * c ^ 2 / 9 * Real.sin ξ
  set g₂_in : ℝ → ℝ := fun ξ ↦ -(2 * c ^ 2 / 9) * (Real.cos (ξ / 2) + Real.cos ξ)
  set g₃_in : ℝ → ℝ := fun ξ ↦ c ^ 2 / 9 * Real.sin (ξ / 2) + 2 * c ^ 2 / 9 * Real.sin ξ
  set g₁ : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ 2 * Real.pi then g₁_in ξ else 0
  set g₂ : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ 2 * Real.pi then g₂_in ξ else 0
  set g₃ : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ 2 * Real.pi then g₃_in ξ else 0
  have hcos_quartic : ∀ ξ, f_in ξ ^ 2 = g_in ξ := by
    intro ξ
    have h4 : Real.cos (ξ / 4) ^ 2 = (1 + Real.cos (ξ / 2)) / 2 := by
      have h := Real.cos_two_mul (ξ / 4)
      rw [show 2 * (ξ / 4) = ξ / 2 by ring] at h; linarith
    have h2 : Real.cos (ξ / 2) ^ 2 = (1 + Real.cos ξ) / 2 := by
      have h := Real.cos_two_mul (ξ / 2)
      rw [show 2 * (ξ / 2) = ξ by ring] at h; linarith
    dsimp [f_in, g_in]
    calc
      ((4 * c / 3) * Real.cos (ξ / 4) ^ 2) ^ 2 =
          (16 * c ^ 2 / 9) * ((1 + Real.cos (ξ / 2)) / 2) ^ 2 := by rw [h4]; ring
      _ = 4 * c ^ 2 / 9 + 8 * c ^ 2 / 9 * Real.cos (ξ / 2) +
            4 * c ^ 2 / 9 * ((1 + Real.cos ξ) / 2) := by rw [← h2]; ring
      _ = _ := by ring
  have hquarter_sq : ∀ x₀, x₀ = 2 * Real.pi ∨ x₀ = -(2 * Real.pi) → ∀ ξ,
      Real.cos (ξ / 4) ^ 2 ≤ (ξ - x₀) ^ 2 / 16 := fun x₀ hx₀ ξ ↦ by
    have hle := pow_le_pow_left₀ (abs_nonneg _) (compacton_cos_quarter_abs_le hx₀ ξ) 2
    rw [sq_abs, sq_abs] at hle; linarith
  have hhalf_d : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) ξ := fun ξ ↦ by
    simpa using (hasDerivAt_id ξ).div_const 2
  have hf_deriv : ∀ ξ, HasDerivAt f (f₁ ξ) ξ :=
    hasDerivAt_piecewise_compacton (F := f) (G := f_in) (G' := f₁_in) (c_bound := c / 12)
      (compactonK22_apply c)
      (fun ξ ↦ by
        have hq : HasDerivAt (fun y : ℝ ↦ y / 4) (1 / 4) ξ := by
          simpa using (hasDerivAt_id ξ).div_const 4
        refine (((hq.cos.fun_pow 2).const_mul (4 * c / 3))).congr_deriv ?_
        have hsin : Real.sin (ξ / 2) = 2 * Real.sin (ξ / 4) * Real.cos (ξ / 4) := by
          simpa [show 2 * (ξ / 4) = ξ / 2 by ring] using Real.sin_two_mul (ξ / 4)
        dsimp [f₁_in]; rw [hsin]; ring)
      (fun x₀ hx₀ ↦ ⟨by rcases hx₀ with rfl | rfl <;> simp [f_in, show 2 * Real.pi / 4 =
          Real.pi / 2 by ring, show -(2 * Real.pi) / 4 = -(Real.pi / 2) by ring], fun ξ ↦ by
        dsimp [f]; rw [compactonK22_apply]
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
          linarith [mul_le_mul_of_nonneg_left (hquarter_sq x₀ hx₀ ξ)
            (by positivity : 0 ≤ 4 * c / 3)]
        · rw [abs_zero]; positivity⟩)
      (fun x₀ hx₀ ↦ by rcases hx₀ with rfl | rfl <;> simp [f₁_in, show 2 * Real.pi / 2 =
          Real.pi by ring, show -(2 * Real.pi) / 2 = -Real.pi by ring])
  have hg_def : ∀ ξ, g ξ = if |ξ| ≤ 2 * Real.pi then g_in ξ else 0 := fun ξ ↦ by
    dsimp [g, f]; rw [compactonK22_apply]; split_ifs; exacts [hcos_quartic ξ, by ring]
  have hg_deriv : ∀ ξ, HasDerivAt g (g₁ ξ) ξ :=
    hasDerivAt_piecewise_compacton (F := g) (G := g_in) (G' := g₁_in) (c_bound := c ^ 2 / 9)
      hg_def
      (fun ξ ↦ (((hasDerivAt_const ξ _).fun_add ((hhalf_d ξ).cos.const_mul _)).fun_add
        ((Real.hasDerivAt_cos ξ).const_mul _)).congr_deriv (by dsimp [g₁_in]; ring))
      (fun x₀ hx₀ ↦ ⟨by rw [← hcos_quartic]; rcases hx₀ with rfl | rfl <;>
          simp [f_in, show 2 * Real.pi / 4 = Real.pi / 2 by ring,
            show -(2 * Real.pi) / 4 = -(Real.pi / 2) by ring], fun ξ ↦ by
        dsimp [g, f]; rw [compactonK22_apply]
        split_ifs
        · have hcos1 : Real.cos (ξ / 4) ^ 4 ≤ Real.cos (ξ / 4) ^ 2 := by
            have hle := Real.cos_sq_le_one (ξ / 4); nlinarith [sq_nonneg (Real.cos (ξ / 4))]
          rw [abs_of_nonneg (sq_nonneg _), mul_pow]
          have hq := hquarter_sq x₀ hx₀ ξ
          nlinarith [mul_le_mul_of_nonneg_left (hcos1.trans hq)
            (by positivity : 0 ≤ 16 * c ^ 2 / 9)]
        · rw [zero_pow (by norm_num), abs_zero]; positivity⟩)
      (fun x₀ hx₀ ↦ by rcases hx₀ with rfl | rfl <;> simp [g₁_in, show 2 * Real.pi / 2 =
          Real.pi by ring, show -(2 * Real.pi) / 2 = -Real.pi by ring])
  have hg₁_deriv : ∀ ξ, HasDerivAt g₁ (g₂ ξ) ξ :=
    hasDerivAt_piecewise_compacton (F := g₁) (G := g₁_in) (G' := g₂_in) (c_bound := c ^ 2 / 9)
      (fun _ ↦ rfl)
      (fun ξ ↦ (((hhalf_d ξ).sin.const_mul _).fun_sub
        ((Real.hasDerivAt_sin ξ).const_mul _)).congr_deriv (by dsimp [g₂_in]; ring))
      (fun x₀ hx₀ ↦ ⟨by rcases hx₀ with rfl | rfl <;> simp [g₁_in, show 2 * Real.pi / 2 =
          Real.pi by ring, show -(2 * Real.pi) / 2 = -Real.pi by ring], fun ξ ↦ by
        dsimp [g₁]
        split_ifs
        · have hsin_eq : |Real.sin (ξ / 2)| ≤ |(ξ - x₀) / 2| := by
            have hs : |Real.sin (ξ / 2)| = |Real.sin ((ξ - x₀) / 2)| := by
              rcases hx₀ with rfl | rfl
              · rw [show ξ / 2 = (ξ - 2 * Real.pi) / 2 + Real.pi by ring, Real.sin_add_pi,
                  abs_neg]
              · rw [show ξ / 2 = (ξ - -(2 * Real.pi)) / 2 - Real.pi by ring, Real.sin_sub_pi,
                  abs_neg]
            rw [hs]; exact Real.abs_sin_le_abs
          have hfac : g₁_in ξ = -(2 * c ^ 2 / 9) * (4 * Real.sin (ξ / 2) *
              Real.cos (ξ / 4) ^ 2) := by
            have h1 : Real.sin ξ = 2 * Real.sin (ξ / 2) * Real.cos (ξ / 2) := by
              simpa [show 2 * (ξ / 2) = ξ by ring] using Real.sin_two_mul (ξ / 2)
            have h2 : 1 + Real.cos (ξ / 2) = 2 * Real.cos (ξ / 4) ^ 2 := by
              have h := Real.cos_two_mul (ξ / 4)
              rw [show 2 * (ξ / 4) = ξ / 2 by ring] at h; linarith
            dsimp [g₁_in]; rw [h1]
            linear_combination -(4 * c ^ 2 / 9) * Real.sin (ξ / 2) * h2
          rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2 / 9),
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
          have h2 := compacton_cos_quarter_abs_le hx₀ ξ
          have h3 : |Real.cos (ξ / 4)| ≤ 1 := Real.abs_cos_le_one _
          have hbd : 4 * |Real.sin (ξ / 2)| * |Real.cos (ξ / 4)| ^ 2 ≤ (ξ - x₀) ^ 2 / 2 := by
            calc
              4 * |Real.sin (ξ / 2)| * |Real.cos (ξ / 4)| ^ 2 ≤
                  4 * |(ξ - x₀) / 2| * (|(ξ - x₀) / 4| * 1) := by
                rw [sq]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hsin_eq (by norm_num))
                  (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
                  (by positivity) (by positivity)
              _ = (ξ - x₀) ^ 2 / 2 := by
                rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_pos (by norm_num : (0 : ℝ) < 4), ← sq_abs (ξ - x₀)]; ring
          nlinarith [mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 2 * c ^ 2 / 9)]
        · rw [abs_zero]; positivity⟩)
      (fun x₀ hx₀ ↦ by rcases hx₀ with rfl | rfl <;> simp [g₂_in, show 2 * Real.pi / 2 =
          Real.pi by ring, show -(2 * Real.pi) / 2 = -Real.pi by ring])
  have hg₂_deriv : ∀ ξ, HasDerivAt g₂ (g₃ ξ) ξ :=
    hasDerivAt_piecewise_compacton (F := g₂) (G := g₂_in) (G' := g₃_in) (c_bound := c ^ 2 / 12)
      (fun _ ↦ rfl)
      (fun ξ ↦ ((hhalf_d ξ).cos.fun_add (Real.hasDerivAt_cos ξ)).const_mul
        (-(2 * c ^ 2 / 9)) |>.congr_deriv (by dsimp [g₃_in]; ring))
      (fun x₀ hx₀ ↦ ⟨by rcases hx₀ with rfl | rfl <;> simp [g₂_in, show 2 * Real.pi / 2 =
          Real.pi by ring, show -(2 * Real.pi) / 2 = -Real.pi by ring], fun ξ ↦ by
        dsimp [g₂]
        split_ifs
        · dsimp [g₂_in]
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2 / 9)]
          set h := ξ - x₀
          have hc1 : Real.cos (ξ / 2) = -Real.cos (h / 2) := by
            rcases hx₀ with rfl | rfl
            · rw [show ξ / 2 = h / 2 + Real.pi by dsimp [h]; ring, Real.cos_add_pi]
            · rw [show ξ / 2 = h / 2 - Real.pi by dsimp [h]; ring, Real.cos_sub_pi]
          have hc2 : Real.cos ξ = Real.cos h := by
            rcases hx₀ with rfl | rfl
            · rw [show ξ = h + 2 * Real.pi by dsimp [h]; ring, Real.cos_add_two_pi]
            · rw [show ξ = h - 2 * Real.pi by dsimp [h]; ring, Real.cos_sub_two_pi]
          have hdiff : Real.cos (ξ / 2) + Real.cos ξ =
              -2 * Real.sin (3 * h / 4) * Real.sin (h / 4) := by
            have hs := Real.cos_sub_cos h (h / 2)
            rw [show (h + h / 2) / 2 = 3 * h / 4 by ring,
              show (h - h / 2) / 2 = h / 4 by ring] at hs
            rw [hc1, hc2]; linarith
          have hbd : |Real.cos (ξ / 2) + Real.cos ξ| ≤ 3 / 8 * h ^ 2 := by
            rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc
              2 * |Real.sin (3 * h / 4)| * |Real.sin (h / 4)| ≤ 2 * |3 * h / 4| * |h / 4| :=
                mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
                  Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
              _ = 3 / 8 * h ^ 2 := by
                rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                  abs_of_pos (by norm_num : (0 : ℝ) < 4), ← sq_abs h]; ring
          nlinarith [mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 2 * c ^ 2 / 9)]
        · rw [abs_zero]; positivity⟩)
      (fun x₀ hx₀ ↦ by rcases hx₀ with rfl | rfl <;> simp [g₃_in, show 2 * Real.pi / 2 =
          Real.pi by ring, show -(2 * Real.pi) / 2 = -Real.pi by ring])
  have hg₃_cont : Continuous g₃ := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    rcases lt_trichotomy |ξ₀| (2 * Real.pi) with hlt | heq | hgt
    · have hnhd : g₃ =ᶠ[𝓝 ξ₀] g₃_in := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy
        dsimp [g₃]; split_ifs <;> [rfl; linarith]
      exact (continuousAt_congr hnhd).mpr (by fun_prop : Continuous g₃_in).continuousAt
    · have hbd : ξ₀ = 2 * Real.pi ∨ ξ₀ = -(2 * Real.pi) := by
        rcases le_or_gt 0 ξ₀ with hξ | hξ
        · exact Or.inl (by linarith [abs_of_nonneg hξ])
        · exact Or.inr (by linarith [abs_of_neg hξ])
      have h3_zero : g₃_in ξ₀ = 0 := by
        rcases hbd with rfl | rfl <;>
          simp [g₃_in, show 2 * Real.pi / 2 = Real.pi by ring,
            show -(2 * Real.pi) / 2 = -Real.pi by ring]
      have hg₃_zero : g₃ ξ₀ = 0 := by
        dsimp [g₃]; split_ifs; exacts [h3_zero, rfl]
      rw [ContinuousAt, hg₃_zero, tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun y : ℝ ↦ |g₃_in y|) (𝓝 ξ₀) (𝓝 0) := by
        have hc : ContinuousAt (fun y : ℝ ↦ |g₃_in y|) ξ₀ :=
          (by fun_prop : Continuous fun y : ℝ ↦ |g₃_in y|).continuousAt
        simpa [h3_zero] using hc.tendsto
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun y ↦ ?_) hlim
      dsimp [g₃]; split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    · have hnhd : g₃ =ᶠ[𝓝 ξ₀] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
        dsimp [g₃]; split_ifs <;> [linarith; rfl]
      exact (continuousAt_congr hnhd).mpr continuousAt_const
  have hg₂_cd : ContDiff ℝ 1 g₂ := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun ξ ↦ (hg₂_deriv ξ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv g₂ = g₃ from funext fun ξ ↦ (hg₂_deriv ξ).deriv]
    exact contDiff_zero.mpr hg₃_cont
  have hg₁_cd : ContDiff ℝ 2 g₁ := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun ξ ↦ (hg₁_deriv ξ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv g₁ = g₂ from funext fun ξ ↦ (hg₁_deriv ξ).deriv]
    exact hg₂_cd
  have hg_cd : ContDiff ℝ 3 g := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun ξ ↦ (hg_deriv ξ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv g = g₁ from funext fun ξ ↦ (hg_deriv ξ).deriv]
    exact hg₁_cd
  have hrpow_t : ∀ t : ℝ, (fun y ↦ travellingWave f c y t ^ (2 : ℝ)) = fun y ↦ g (y - c * t) :=
    fun t ↦ funext fun y ↦ by rw [travellingWave_apply]; exact Real.rpow_two (f (y - c * t))
  have hg_t_cd : ∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ travellingWave f c y t ^ (2 : ℝ)) := fun t ↦ by
    rw [hrpow_t t]
    exact hg_cd.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun x t ↦ by rw [travellingWave_apply]; exact compactonK22_nonneg hc (x - c * t),
    fun x t ↦ ?_, fun t ↦ (hg_t_cd t).of_le (by norm_num), hg_t_cd, fun x t ↦ ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have hfun : (fun s ↦ travellingWave f c x s) = fun s ↦ f (x - c * s) :=
      funext fun s ↦ travellingWave_apply f c x s
    rw [hfun]
    exact ((hf_deriv (x - c * t)).comp t hlin).differentiableAt
  · have hshift : ∀ (F F' : ℝ → ℝ), (∀ ξ, HasDerivAt F (F' ξ) ξ) →
        ∀ y, deriv (fun z ↦ F (z - c * t)) y = F' (y - c * t) := fun F F' hF y ↦ by
      have hd : HasDerivAt (fun z ↦ F (z - c * t)) (F' (y - c * t)) y :=
        ((hF (y - c * t)).comp y ((hasDerivAt_id y).sub_const (c * t))).congr_deriv (by ring)
      exact hd.deriv
    have ht : partialT (travellingWave f c) x t = -c * f₁ (x - c * t) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_sub x
      have hc0 := (hf_deriv (x - c * t)).comp t hlin
      have hc' : HasDerivAt (fun s ↦ f (x - c * s)) (-c * f₁ (x - c * t)) t := by
        simpa [Function.comp_def, mul_comm] using hc0
      rw [partialT_apply]
      have hfun : (fun s ↦ travellingWave f c x s) = fun s ↦ f (x - c * s) :=
        funext fun s ↦ travellingWave_apply f c x s
      rw [hfun]
      exact hc'.deriv
    have hx1 : ∀ y, partialX (fun z s ↦ travellingWave f c z s ^ (2 : ℝ)) y t = g₁ (y - c * t) :=
      fun y ↦ by rw [partialX_apply, hrpow_t t]; exact hshift g g₁ hg_deriv y
    have hx2 : ∀ y, partialX2 (fun z s ↦ travellingWave f c z s ^ (2 : ℝ)) y t = g₂ (y - c * t) :=
      fun y ↦ by rw [partialX2_apply, show (fun z ↦ partialX _ z t) = _ from funext hx1]
                 exact hshift g₁ g₂ hg₁_deriv y
    have hx3 : partialX3 (fun z s ↦ travellingWave f c z s ^ (2 : ℝ)) x t = g₃ (x - c * t) := by
      rw [partialX3_apply, show (fun z ↦ partialX2 _ z t) = _ from funext hx2]
      exact hshift g₂ g₃ hg₂_deriv x
    rw [ht, hx1 x, hx3]
    dsimp [f₁, g₁, g₃, f₁_in, g₁_in, g₃_in]
    split_ifs <;> ring

end Papers.arxiv_2508_18994
