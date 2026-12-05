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
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Jacobi Elliptic and Kink Solitons of Generalized mKdV and Cubic NLS

Formalizes Section 3 (Eqs. 23–36) of `arXiv:2508.18994v1`: the Jacobi elliptic `sn` and
imaginary-modulus `sd` travelling-wave solutions of the generalized mKdV equation, their `m = 1`
hyperbolic kink, anti-kink, and singular tangent branches, and the corresponding complex
polynomial ODE solitons and real defocusing dark solitons of the cubic NLS equation.

## Main declarations

* `Papers.arxiv_2508_18994.contDiff_jacobiSnExt`, `deriv_deriv_jacobiSnExt`,
  `jacobiSdNegParam`, `contDiff_jacobiSdNegParam`, `deriv_jacobiSdNegParam`,
  `deriv_deriv_jacobiSdNegParam`: second-order Duffing ODEs for `TauCeti.Real.jacobiSnExt` and
  the imaginary-modulus `sd` function.
* `Papers.arxiv_2508_18994.deltaPlus`, `deltaMinus`, `snModulusParam`, `genMkdvSnProfile`,
  `genMkdvSnProfile_first_integral_legendreF`, `genMkdvSnProfile_satisfies_duffingODE_of_nonpos`,
  `genMkdvSnProfile_satisfies_duffingODE_of_pos`, `genMkdvSnSoliton_isGenMKdVSolution_of_neg`,
  `genMkdvSnSoliton_isGenMKdVSolution_of_pos`: Jacobi elliptic `sn`/`sd` solutions of Eq. (21) and
  Eq. (9) (Eqs. 23–26).
* `Papers.arxiv_2508_18994.snModulusParam_eq_one_iff`, `genMkdv_critical_speed_sq_iff`,
  `genMkdvKinkProfile`, `genMkdvKink_isGenMKdVSolution`, `genMkdvAntiKink_isGenMKdVSolution`,
  `genMkdvKink_neg_two_two_isGenMKdVSolution`, `genMkdvTanProfile`,
  `genMkdvTanProfile_satisfies_duffingODE`: `m = 1` hyperbolic kink/anti-kink solitons and
  singular tangent branches (Eqs. 27–30).
* `Papers.arxiv_2508_18994.muPlus`, `muMinus`, `nlsSnModulusParam`, `nlsCriticalEta₁`,
  `nlsCriticalEta₂`, `nlsComplexKinkProfile`, `nlsComplexTanProfile`,
  `nlsComplexKinkProfile_satisfies_polyODE`, `nlsComplexTanProfile_satisfies_polyODE`,
  `nlsDarkKinkProfile`, `nlsDarkKink_isNLSSolution`, `nlsSnSoliton_isNLSSolution_of_neg`,
  `nlsSnSoliton_isNLSSolution_of_pos`: NLS complex polynomial ODE solutions and real defocusing /
  focusing `IsNLSSolution` waves (Eqs. 33–36).

## Source correspondence

* `integrable.tex` (`arXiv:2508.18994v1`):
  - Eqs. (23)–(26) (`lines 147–161`): `deltaPlus`, `deltaMinus`, `snModulusParam`,
    `genMkdvSnProfile`, `genMkdvSnProfile_first_integral_legendreF`,
    `genMkdvSnSoliton_isGenMKdVSolution_of_neg`, `genMkdvSnSoliton_isGenMKdVSolution_of_pos`.
  - Eqs. (27)–(30) & Figs. 4–5 (`lines 164–188`): `snModulusParam_eq_one_iff`,
    `genMkdv_critical_speed_sq_iff`, `genMkdvKinkProfile`, `genMkdvKink_isGenMKdVSolution`,
    `genMkdvAntiKink_isGenMKdVSolution`, `genMkdvKink_neg_two_two_isGenMKdVSolution`,
    `genMkdvTanProfile`, `genMkdvTanProfile_satisfies_duffingODE`.
  - Eqs. (33)–(36) (`lines 198–218`): `muPlus`, `muMinus`, `nlsSnModulusParam`,
    `nlsCriticalEta₁`, `nlsCriticalEta₂`, `nlsComplexKinkProfile`, `nlsComplexTanProfile`,
    `nlsDarkKinkProfile`, `nlsDarkKink_isNLSSolution`.
-/

public section

namespace Papers.arxiv_2508_18994

open Filter Topology TauCeti.Real

private lemma sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma deriv_deriv_const_mul_comp_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (A ω ξ : ℝ) :
    deriv (deriv (fun y ↦ A * f (ω * y))) ξ = A * ω ^ 2 * deriv (deriv f) (ω * ξ) := by
  have hd1 : deriv (fun y ↦ A * f (ω * y)) = fun y ↦ A * ω * deriv f (ω * y) := by
    ext y
    have hlin : HasDerivAt (fun z : ℝ ↦ ω * z) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have hfd : HasDerivAt f (deriv f (ω * y)) (ω * y) :=
      ((hf.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have hc : HasDerivAt (fun z ↦ A * f (ω * z)) (A * (deriv f (ω * y) * ω)) y :=
      (hfd.comp y hlin).const_mul A
    rw [hc.deriv]
    ring
  rw [hd1]
  have hf1 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (hf.of_le (by norm_num))
  have hlin : HasDerivAt (fun z : ℝ ↦ ω * z) ω ξ := by
    simpa using (hasDerivAt_id ξ).const_mul ω
  have hfd2 : HasDerivAt (deriv f) (deriv (deriv f) (ω * ξ)) (ω * ξ) :=
    ((hf1.differentiable (by norm_num)).differentiableAt).hasDerivAt
  have hc2 : HasDerivAt (fun z ↦ A * ω * deriv f (ω * z))
      (A * ω * (deriv (deriv f) (ω * ξ) * ω)) ξ :=
    (hfd2.comp ξ hlin).const_mul (A * ω)
  rw [hc2.deriv]
  ring

/-! ### Universal `jacobiSnExt` and negative-modulus `sd` ODE identities -/

/-- Global smoothness of `TauCeti.Real.jacobiSnExt k` on `ℝ` for every real modulus `k`. -/
theorem contDiff_jacobiSnExt (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (jacobiSnExt k) :=
  (analyticOnNhd_jacobiSnExt k).contDiff

private lemma contDiff_jacobiCnExt (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (jacobiCnExt k) :=
  (analyticOnNhd_jacobiCnExt k).contDiff

private lemma contDiff_jacobiDnExt (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (jacobiDnExt k) :=
  (analyticOnNhd_jacobiDnExt k).contDiff

/-- Universal second-order Duffing ODE for `jacobiSnExt`:
`sn''(k, u) = -(1 + k^2) sn(k, u) + 2 k^2 sn(k, u)^3` for all `k u : ℝ`. -/
theorem deriv_deriv_jacobiSnExt (k u : ℝ) :
    deriv (deriv (jacobiSnExt k)) u =
      -(1 + k ^ 2) * jacobiSnExt k u + 2 * k ^ 2 * jacobiSnExt k u ^ 3 := by
  have hd1 : deriv (jacobiSnExt k) = fun v ↦ jacobiCnExt k v * jacobiDnExt k v := by
    ext v
    exact (hasDerivAt_jacobiSnExt k v).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun v ↦ jacobiCnExt k v * jacobiDnExt k v)
      ((-jacobiSnExt k u * jacobiDnExt k u) * jacobiDnExt k u +
        jacobiCnExt k u * (-k ^ 2 * jacobiSnExt k u * jacobiCnExt k u)) u :=
    (hasDerivAt_jacobiCnExt k u).fun_mul (hasDerivAt_jacobiDnExt k u)
  rw [hd2.deriv]
  have hsc : jacobiCnExt k u ^ 2 = 1 - jacobiSnExt k u ^ 2 := by
    linarith [jacobiSnExt_sq_add_jacobiCnExt_sq k u]
  have hsd : jacobiDnExt k u ^ 2 = 1 - k ^ 2 * jacobiSnExt k u ^ 2 := by
    linarith [jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u]
  calc
    (-jacobiSnExt k u * jacobiDnExt k u) * jacobiDnExt k u +
        jacobiCnExt k u * (-k ^ 2 * jacobiSnExt k u * jacobiCnExt k u)
      = -jacobiSnExt k u * jacobiDnExt k u ^ 2 -
          k ^ 2 * jacobiSnExt k u * jacobiCnExt k u ^ 2 := by ring
    _ = -jacobiSnExt k u * (1 - k ^ 2 * jacobiSnExt k u ^ 2) -
          k ^ 2 * jacobiSnExt k u * (1 - jacobiSnExt k u ^ 2) := by rw [hsd, hsc]
    _ = -(1 + k ^ 2) * jacobiSnExt k u + 2 * k ^ 2 * jacobiSnExt k u ^ 3 := by ring

/-- Real imaginary-modulus Jacobi `sd` function for `m = -mp ≤ 0`, defined via Jacobi's
imaginary-modulus transformation `(1 / √(1 + mp)) sn(√(mp / (1 + mp)), √(1 + mp) u) / dn(...)`. -/
noncomputable def jacobiSdNegParam (mp u : ℝ) : ℝ :=
  (1 / √(1 + mp)) *
    jacobiSnExt (√(mp / (1 + mp))) (√(1 + mp) * u) /
      jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u)

/-- Unfolding identity for `jacobiSdNegParam`. -/
theorem jacobiSdNegParam_def (mp u : ℝ) :
    jacobiSdNegParam mp u =
      (1 / √(1 + mp)) *
        jacobiSnExt (√(mp / (1 + mp))) (√(1 + mp) * u) /
          jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u) :=
  (rfl)

private lemma sdParam_sq_lt_one {mp : ℝ} (hmp : 0 ≤ mp) :
    (√(mp / (1 + mp))) ^ 2 < 1 := by
  have h1 : 0 < 1 + mp := by linarith
  rw [Real.sq_sqrt (div_nonneg hmp h1.le), div_lt_one h1]
  linarith

/-- Positivity of the denominator `jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u)` (`0 ≤ mp`). -/
theorem jacobiDnExt_sdParam_pos {mp : ℝ} (hmp : 0 ≤ mp) (u : ℝ) :
    0 < jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u) :=
  jacobiDnExt_pos_of_sq_le_one (sdParam_sq_lt_one hmp).le (√(1 + mp) * u)

/-- Smoothness of `jacobiSdNegParam mp` for every `0 ≤ mp`. -/
theorem contDiff_jacobiSdNegParam {mp : ℝ} (hmp : 0 ≤ mp) {n : WithTop ℕ∞} :
    ContDiff ℝ n (jacobiSdNegParam mp) := by
  have hfn : jacobiSdNegParam mp =
      fun u ↦ (1 / √(1 + mp)) * jacobiSnExt (√(mp / (1 + mp))) (√(1 + mp) * u) /
        jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u) :=
    funext (jacobiSdNegParam_def mp)
  rw [hfn]
  have hnum : ContDiff ℝ n
      (fun u ↦ (1 / √(1 + mp)) * jacobiSnExt (√(mp / (1 + mp))) (√(1 + mp) * u)) :=
    contDiff_const.mul ((contDiff_jacobiSnExt _).comp (contDiff_const.mul contDiff_id))
  have hden : ContDiff ℝ n (fun u ↦ jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u)) :=
    (contDiff_jacobiDnExt _).comp (contDiff_const.mul contDiff_id)
  exact hnum.div hden fun u ↦ (jacobiDnExt_sdParam_pos hmp u).ne'

/-- Value of `jacobiSdNegParam` at zero. -/
@[simp]
theorem jacobiSdNegParam_zero (mp : ℝ) : jacobiSdNegParam mp 0 = 0 := by
  simp [jacobiSdNegParam_def]

/-- First-derivative `HasDerivAt` formula (`cn / dn^2`) for `jacobiSdNegParam mp` (`0 ≤ mp`). -/
theorem hasDerivAt_jacobiSdNegParam {mp : ℝ} (hmp : 0 ≤ mp) (u : ℝ) :
    HasDerivAt (jacobiSdNegParam mp)
      (jacobiCnExt (√(mp / (1 + mp))) (√(1 + mp) * u) /
        jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u) ^ 2) u := by
  set σ := √(1 + mp)
  set k := √(mp / (1 + mp))
  have h1 : 0 < 1 + mp := by linarith
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hlin : HasDerivAt (fun v : ℝ ↦ σ * v) σ u := by
    simpa using (hasDerivAt_id u).const_mul σ
  have hsn : HasDerivAt (fun v ↦ jacobiSnExt k (σ * v))
      (jacobiCnExt k (σ * u) * jacobiDnExt k (σ * u) * σ) u :=
    (hasDerivAt_jacobiSnExt k (σ * u)).comp u hlin
  have hdn : HasDerivAt (fun v ↦ jacobiDnExt k (σ * v))
      (-k ^ 2 * jacobiSnExt k (σ * u) * jacobiCnExt k (σ * u) * σ) u :=
    (hasDerivAt_jacobiDnExt k (σ * u)).comp u hlin
  have hdn_ne : jacobiDnExt k (σ * u) ≠ 0 := (jacobiDnExt_sdParam_pos hmp u).ne'
  have hquot := (hsn.const_mul (1 / σ)).div hdn hdn_ne
  have hfn : jacobiSdNegParam mp =
      fun v ↦ (1 / σ) * jacobiSnExt k (σ * v) / jacobiDnExt k (σ * v) :=
    funext (jacobiSdNegParam_def mp)
  rw [hfn]
  refine hquot.congr_deriv ?_
  have hid := jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k (σ * u)
  calc
    (1 / σ * (jacobiCnExt k (σ * u) * jacobiDnExt k (σ * u) * σ) * jacobiDnExt k (σ * u) -
        1 / σ * jacobiSnExt k (σ * u) *
          (-k ^ 2 * jacobiSnExt k (σ * u) * jacobiCnExt k (σ * u) * σ)) /
        jacobiDnExt k (σ * u) ^ 2
      = jacobiCnExt k (σ * u) *
          (jacobiDnExt k (σ * u) ^ 2 + k ^ 2 * jacobiSnExt k (σ * u) ^ 2) /
          jacobiDnExt k (σ * u) ^ 2 := by
        field_simp [hσ_ne, hdn_ne]
        ring
    _ = jacobiCnExt k (σ * u) / jacobiDnExt k (σ * u) ^ 2 := by rw [hid, mul_one]

/-- Derivative of `jacobiSdNegParam mp` for `0 ≤ mp`: `cn / dn^2`. -/
theorem deriv_jacobiSdNegParam {mp : ℝ} (hmp : 0 ≤ mp) (u : ℝ) :
    deriv (jacobiSdNegParam mp) u =
      jacobiCnExt (√(mp / (1 + mp))) (√(1 + mp) * u) /
        jacobiDnExt (√(mp / (1 + mp))) (√(1 + mp) * u) ^ 2 :=
  (hasDerivAt_jacobiSdNegParam hmp u).deriv

/-- Derivative of `jacobiSdNegParam mp` at zero equals `1` for `0 ≤ mp`. -/
@[simp]
theorem deriv_jacobiSdNegParam_zero {mp : ℝ} (hmp : 0 ≤ mp) :
    deriv (jacobiSdNegParam mp) 0 = 1 := by
  rw [deriv_jacobiSdNegParam hmp 0]
  simp

/-- Second-order Duffing ODE for `jacobiSdNegParam`:
`y''(u) = -(1 - mp) y(u) - 2 mp y(u)^3` for all `0 ≤ mp` and `u : ℝ`. -/
theorem deriv_deriv_jacobiSdNegParam {mp : ℝ} (hmp : 0 ≤ mp) (u : ℝ) :
    deriv (deriv (jacobiSdNegParam mp)) u =
      -(1 - mp) * jacobiSdNegParam mp u - 2 * mp * jacobiSdNegParam mp u ^ 3 := by
  set σ := √(1 + mp)
  set k := √(mp / (1 + mp))
  have h1 : 0 < 1 + mp := by linarith
  have hσ_sq : σ ^ 2 = 1 + mp := Real.sq_sqrt h1.le
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hk_sq : k ^ 2 = mp / (1 + mp) := Real.sq_sqrt (div_nonneg hmp h1.le)
  have hd1 : deriv (jacobiSdNegParam mp) =
      fun v ↦ jacobiCnExt k (σ * v) / jacobiDnExt k (σ * v) ^ 2 :=
    funext (deriv_jacobiSdNegParam hmp)
  rw [hd1]
  have hlin : HasDerivAt (fun v : ℝ ↦ σ * v) σ u := by
    simpa using (hasDerivAt_id u).const_mul σ
  have hcn : HasDerivAt (fun v ↦ jacobiCnExt k (σ * v))
      (-jacobiSnExt k (σ * u) * jacobiDnExt k (σ * u) * σ) u :=
    (hasDerivAt_jacobiCnExt k (σ * u)).comp u hlin
  have hdn : HasDerivAt (fun v ↦ jacobiDnExt k (σ * v))
      (-k ^ 2 * jacobiSnExt k (σ * u) * jacobiCnExt k (σ * u) * σ) u :=
    (hasDerivAt_jacobiDnExt k (σ * u)).comp u hlin
  have hdn_ne : jacobiDnExt k (σ * u) ≠ 0 := (jacobiDnExt_sdParam_pos hmp u).ne'
  have hdn2 : HasDerivAt (fun v ↦ jacobiDnExt k (σ * v) ^ 2)
      (2 * jacobiDnExt k (σ * u) *
        (-k ^ 2 * jacobiSnExt k (σ * u) * jacobiCnExt k (σ * u) * σ)) u := by
    convert hdn.fun_pow 2 using 1
    norm_num
  have hquot := hcn.div hdn2 (pow_ne_zero 2 hdn_ne)
  have hdiv_fn : (fun v ↦ jacobiCnExt k (σ * v) / jacobiDnExt k (σ * v) ^ 2) =
      (fun v ↦ jacobiCnExt k (σ * v)) / fun v ↦ jacobiDnExt k (σ * v) ^ 2 := rfl
  rw [hdiv_fn, hquot.deriv, jacobiSdNegParam_def]
  set S := jacobiSnExt k (σ * u)
  set C := jacobiCnExt k (σ * u)
  set D := jacobiDnExt k (σ * u)
  have hC2 : C ^ 2 = 1 - S ^ 2 := by linarith [jacobiSnExt_sq_add_jacobiCnExt_sq k (σ * u)]
  have hD2 : D ^ 2 = 1 - k ^ 2 * S ^ 2 := by
    linarith [jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k (σ * u)]
  have hnum :
      σ ^ 2 * (-D ^ 2 + 2 * k ^ 2 * C ^ 2) = -(1 - mp) * D ^ 2 - 2 * mp * (S ^ 2 / σ ^ 2) := by
    rw [hσ_sq, hk_sq, hC2, hD2, hk_sq]
    have h1ne : 1 + mp ≠ 0 := h1.ne'
    field_simp [h1ne]
    ring
  calc
    ((-S * D * σ) * D ^ 2 - C * (2 * D * (-k ^ 2 * S * C * σ))) / (D ^ 2) ^ 2
      = (S / (σ * D ^ 3)) * (σ ^ 2 * (-D ^ 2 + 2 * k ^ 2 * C ^ 2)) := by
        field_simp [hσ_ne, hdn_ne]
        ring
    _ = (S / (σ * D ^ 3)) * (-(1 - mp) * D ^ 2 - 2 * mp * (S ^ 2 / σ ^ 2)) := by rw [hnum]
    _ = -(1 - mp) * (1 / σ * S / D) - 2 * mp * (1 / σ * S / D) ^ 3 := by
        field_simp [hσ_ne, hdn_ne]

/-! ### Generalized mKdV Jacobi `sn` travelling wave (Eqs. 23–26) -/

/-- Characteristic root `δ_+ = a + √(a^2 + 2 b)` (Eq. 25). -/
noncomputable def deltaPlus (a b : ℝ) : ℝ :=
  a + √(a ^ 2 + 2 * b)

/-- Unfolding identity for `deltaPlus`. -/
theorem deltaPlus_def (a b : ℝ) : deltaPlus a b = a + √(a ^ 2 + 2 * b) :=
  (rfl)

/-- Characteristic root `δ_- = a - √(a^2 + 2 b)` (Eq. 25). -/
noncomputable def deltaMinus (a b : ℝ) : ℝ :=
  a - √(a ^ 2 + 2 * b)

/-- Unfolding identity for `deltaMinus`. -/
theorem deltaMinus_def (a b : ℝ) : deltaMinus a b = a - √(a ^ 2 + 2 * b) :=
  (rfl)

/-- Elliptic modulus parameter `m = δ_+ / δ_-` (Eq. 25). -/
noncomputable def snModulusParam (a b : ℝ) : ℝ :=
  deltaPlus a b / deltaMinus a b

/-- Unfolding identity for `snModulusParam`. -/
theorem snModulusParam_def (a b : ℝ) :
    snModulusParam a b = deltaPlus a b / deltaMinus a b :=
  (rfl)

/-- Sum of characteristic roots `δ_+ + δ_- = 2 a`. -/
theorem deltaPlus_add_deltaMinus (a b : ℝ) : deltaPlus a b + deltaMinus a b = 2 * a := by
  dsimp [deltaPlus, deltaMinus]
  ring

/-- Product of characteristic roots `δ_+ * δ_- = -2 b` when `0 ≤ a^2 + 2 b`. -/
theorem deltaPlus_mul_deltaMinus {a b : ℝ} (hdisc : 0 ≤ a ^ 2 + 2 * b) :
    deltaPlus a b * deltaMinus a b = -2 * b := by
  dsimp [deltaPlus, deltaMinus]
  calc
    (a + √(a ^ 2 + 2 * b)) * (a - √(a ^ 2 + 2 * b)) = a ^ 2 - (√(a ^ 2 + 2 * b)) ^ 2 := by ring
    _ = a ^ 2 - (a ^ 2 + 2 * b) := by rw [Real.sq_sqrt hdisc]
    _ = -2 * b := by ring

private lemma delta_signs_of_neg {a b : ℝ} (ha : a < 0) (hb1 : -(a ^ 2) / 2 ≤ b) (hb2 : b < 0) :
    0 ≤ a ^ 2 + 2 * b ∧ deltaPlus a b < 0 ∧ deltaMinus a b < 0 ∧
      deltaMinus a b ≤ deltaPlus a b := by
  have hdisc : 0 ≤ a ^ 2 + 2 * b := by linarith
  have hlt : a ^ 2 + 2 * b < a ^ 2 := by linarith
  have hsqrt_lt : √(a ^ 2 + 2 * b) < -a := by
    calc
      √(a ^ 2 + 2 * b) < √(a ^ 2) := Real.sqrt_lt_sqrt hdisc hlt
      _ = |a| := Real.sqrt_sq_eq_abs a
      _ = -a := abs_of_neg ha
  have hdp : deltaPlus a b < 0 := by dsimp [deltaPlus]; linarith
  have hdm : deltaMinus a b < 0 := by
    dsimp [deltaMinus]; linarith [Real.sqrt_nonneg (a ^ 2 + 2 * b)]
  have hle : deltaMinus a b ≤ deltaPlus a b := by
    dsimp [deltaPlus, deltaMinus]
    linarith [Real.sqrt_nonneg (a ^ 2 + 2 * b)]
  exact ⟨hdisc, hdp, hdm, hle⟩

private lemma delta_signs_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < a ^ 2 + 2 * b ∧ 0 < deltaPlus a b ∧ deltaMinus a b < 0 := by
  have hdisc : 0 < a ^ 2 + 2 * b := by linarith [sq_nonneg a]
  have hsqrt_gt : |a| < √(a ^ 2 + 2 * b) := by
    calc
      |a| = √(a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
      _ < √(a ^ 2 + 2 * b) := Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  exact ⟨hdisc, by dsimp [deltaPlus]; linarith [neg_abs_le a],
    by dsimp [deltaMinus]; linarith [le_abs_self a]⟩

/-- For `a < 0` and `-a^2 / 2 < b < 0`, the modulus parameter lies strictly in `(0, 1)`. -/
theorem snModulusParam_pos_of_neg {a b : ℝ} (ha : a < 0) (hb1 : -(a ^ 2) / 2 < b) (hb2 : b < 0) :
    0 < snModulusParam a b ∧ snModulusParam a b < 1 := by
  obtain ⟨_, hdp, hdm, _⟩ := delta_signs_of_neg ha hb1.le hb2
  have hlt : deltaMinus a b < deltaPlus a b := by
    dsimp [deltaPlus, deltaMinus]
    linarith [Real.sqrt_pos.mpr (show 0 < a ^ 2 + 2 * b by linarith)]
  rw [snModulusParam_def]
  exact ⟨div_pos_of_neg_of_neg hdp hdm, (div_lt_one_of_neg hdm).mpr hlt⟩

/-- For `b > 0`, the modulus parameter `snModulusParam a b` is strictly negative. -/
theorem snModulusParam_neg_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) : snModulusParam a b < 0 := by
  obtain ⟨_, hdp, hdm⟩ := delta_signs_of_pos a hb
  exact div_neg_of_pos_of_neg hdp hdm

/-- Generalized mKdV Jacobi elliptic travelling-wave profile (Eq. 26), covering both the classical
`sn` regime `b ≤ 0` (`a < 0`, `-a^2 / 2 ≤ b ≤ 0`) and the imaginary-modulus `sd` branch
`0 < b`. -/
noncomputable def genMkdvSnProfile (a b ξ : ℝ) : ℝ :=
  if b ≤ 0 then
    (2 / deltaMinus a b) * √(b / deltaPlus a b) *
      jacobiSnExt (√(snModulusParam a b)) (√(-deltaMinus a b / 2) * ξ)
  else
    (2 / deltaMinus a b) * √(b / deltaPlus a b) *
      jacobiSdNegParam (-snModulusParam a b) (√(-deltaMinus a b / 2) * ξ)

/-- Unfolding identity for `genMkdvSnProfile`. -/
theorem genMkdvSnProfile_def (a b ξ : ℝ) :
    genMkdvSnProfile a b ξ =
      if b ≤ 0 then
        (2 / deltaMinus a b) * √(b / deltaPlus a b) *
          jacobiSnExt (√(snModulusParam a b)) (√(-deltaMinus a b / 2) * ξ)
      else
        (2 / deltaMinus a b) * √(b / deltaPlus a b) *
          jacobiSdNegParam (-snModulusParam a b) (√(-deltaMinus a b / 2) * ξ) :=
  (rfl)

/-- Branch reduction of `genMkdvSnProfile` for `b ≤ 0`. -/
theorem genMkdvSnProfile_of_nonpos (a : ℝ) {b : ℝ} (hb : b ≤ 0) (ξ : ℝ) :
    genMkdvSnProfile a b ξ =
      (2 / deltaMinus a b) * √(b / deltaPlus a b) *
        jacobiSnExt (√(snModulusParam a b)) (√(-deltaMinus a b / 2) * ξ) := by
  simp [genMkdvSnProfile_def, hb]

/-- Branch reduction of `genMkdvSnProfile` for `0 < b`. -/
theorem genMkdvSnProfile_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    genMkdvSnProfile a b ξ =
      (2 / deltaMinus a b) * √(b / deltaPlus a b) *
        jacobiSdNegParam (-snModulusParam a b) (√(-deltaMinus a b / 2) * ξ) := by
  simp [genMkdvSnProfile_def, not_le_of_gt hb]

/-- Value of `genMkdvSnProfile` at zero. -/
@[simp]
theorem genMkdvSnProfile_zero (a b : ℝ) : genMkdvSnProfile a b 0 = 0 := by
  by_cases hb : b ≤ 0
  · simp [genMkdvSnProfile_of_nonpos a hb]
  · simp [genMkdvSnProfile_of_pos a (lt_of_not_ge hb)]

/-- Smoothness of `genMkdvSnProfile a b` for all parameters `a b : ℝ`. -/
theorem contDiff_genMkdvSnProfile (a b : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (genMkdvSnProfile a b) := by
  by_cases hb : b ≤ 0
  · rw [show genMkdvSnProfile a b = fun ξ ↦
        (2 / deltaMinus a b) * √(b / deltaPlus a b) *
          jacobiSnExt (√(snModulusParam a b)) (√(-deltaMinus a b / 2) * ξ) from
      funext (genMkdvSnProfile_of_nonpos a hb)]
    exact contDiff_const.mul ((contDiff_jacobiSnExt _).comp (contDiff_const.mul contDiff_id))
  · have hbp : 0 < b := lt_of_not_ge hb
    have hmp : 0 ≤ -snModulusParam a b := neg_nonneg.mpr (snModulusParam_neg_of_pos a hbp).le
    rw [show genMkdvSnProfile a b = fun ξ ↦
        (2 / deltaMinus a b) * √(b / deltaPlus a b) *
          jacobiSdNegParam (-snModulusParam a b) (√(-deltaMinus a b / 2) * ξ) from
      funext (genMkdvSnProfile_of_pos a hbp)]
    exact contDiff_const.mul
      ((contDiff_jacobiSdNegParam hmp).comp (contDiff_const.mul contDiff_id))

/-- Repaired real first-integral relation (Eqs. 23–24) for `genMkdvSnProfile`: on the primary
monotonic branch `|√(-δ_- / 2) * ξ| ≤ K(√m)` for `a < 0` and `-a^2 / 2 < b < 0`,
`√(2 / (-δ_-)) F(arcsin(-√(b / δ_+) f_g(ξ)), √m) = ξ`. -/
theorem genMkdvSnProfile_first_integral_legendreF {a b ξ : ℝ} (ha : a < 0)
    (hb1 : -(a ^ 2) / 2 < b) (hb2 : b < 0)
    (hξ : |√(-deltaMinus a b / 2) * ξ| ≤ legendreK (√(snModulusParam a b))) :
    √(2 / (-deltaMinus a b)) *
        legendreF (Real.arcsin (-√(b / deltaPlus a b) * genMkdvSnProfile a b ξ))
          (√(snModulusParam a b)) = ξ := by
  obtain ⟨hdisc, hdp, hdm, _⟩ := delta_signs_of_neg ha hb1.le hb2
  obtain ⟨hm_pos, hm_lt⟩ := snModulusParam_pos_of_neg ha hb1 hb2
  set k := √(snModulusParam a b)
  set ω := √(-deltaMinus a b / 2)
  have hk2 : k ^ 2 < 1 := by rwa [Real.sq_sqrt hm_pos.le]
  have hbdp_pos : 0 < b / deltaPlus a b := div_pos_of_neg_of_neg hb2 hdp
  have hprod : -√(b / deltaPlus a b) * ((2 / deltaMinus a b) * √(b / deltaPlus a b)) = 1 := by
    have hsq : √(b / deltaPlus a b) * √(b / deltaPlus a b) = b / deltaPlus a b :=
      Real.mul_self_sqrt hbdp_pos.le
    have hmul := deltaPlus_mul_deltaMinus hdisc
    have hdp_ne : deltaPlus a b ≠ 0 := hdp.ne
    have hdm_ne : deltaMinus a b ≠ 0 := hdm.ne
    calc
      -√(b / deltaPlus a b) * ((2 / deltaMinus a b) * √(b / deltaPlus a b))
        = -(2 * (√(b / deltaPlus a b) * √(b / deltaPlus a b))) / deltaMinus a b := by ring
      _ = -(2 * (b / deltaPlus a b)) / deltaMinus a b := by rw [hsq]
      _ = (-2 * b) / (deltaPlus a b * deltaMinus a b) := by field_simp [hdp_ne, hdm_ne]
      _ = (-2 * b) / (-2 * b) := by rw [hmul]
      _ = 1 := div_self (by linarith)
  have harg : -√(b / deltaPlus a b) * genMkdvSnProfile a b ξ = Real.sin (jacobiAm k (ω * ξ)) := by
    rw [genMkdvSnProfile_of_nonpos a hb2.le, ← mul_assoc, hprod, one_mul,
      jacobiSnExt_of_sq_lt_one hk2, jacobiSn_def]
  have hbounds := abs_le.mp hξ
  have hmono := (strictMono_jacobiAm k).monotone
  have hlo : -(Real.pi / 2) ≤ jacobiAm k (ω * ξ) := by
    have h := hmono hbounds.1
    rwa [jacobiAm_neg, jacobiAm_legendreK hk2] at h
  have hhi : jacobiAm k (ω * ξ) ≤ Real.pi / 2 := by
    have h := hmono hbounds.2
    rwa [jacobiAm_legendreK hk2] at h
  rw [harg, Real.arcsin_sin hlo hhi, legendreF_jacobiAm hk2]
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hω_inv : √(2 / (-deltaMinus a b)) = ω⁻¹ := by rw [← Real.sqrt_inv, inv_div]
  rw [hω_inv, ← mul_assoc, inv_mul_cancel₀ hω_pos.ne', one_mul]

private lemma genMkdv_amp_sq {a b : ℝ} (hdisc : 0 ≤ a ^ 2 + 2 * b)
    (hdp : deltaPlus a b ≠ 0) (hdm : deltaMinus a b ≠ 0) (hbdp : 0 ≤ b / deltaPlus a b) :
    ((2 / deltaMinus a b) * √(b / deltaPlus a b)) ^ 2 = -2 / deltaMinus a b := by
  have hmul := deltaPlus_mul_deltaMinus hdisc
  rw [mul_pow, Real.sq_sqrt hbdp]
  have h2b : 2 * b = -(deltaPlus a b * deltaMinus a b) := by linarith
  calc
    (2 / deltaMinus a b) ^ 2 * (b / deltaPlus a b)
      = 2 * (2 * b) / (deltaMinus a b ^ 2 * deltaPlus a b) := by ring
    _ = 2 * (-(deltaPlus a b * deltaMinus a b)) / (deltaMinus a b ^ 2 * deltaPlus a b) := by
        rw [h2b]
    _ = -2 / deltaMinus a b := by field_simp [hdp, hdm]

/-- In the classical `sn` regime `a < 0`, `-a^2 / 2 ≤ b ≤ 0`, `genMkdvSnProfile a b` solves the
Duffing ODE `f'' - a f + b f^3 = 0` (Eq. 21). -/
theorem genMkdvSnProfile_satisfies_duffingODE_of_nonpos {a b : ℝ} (ha : a < 0)
    (hb1 : -(a ^ 2) / 2 ≤ b) (hb2 : b ≤ 0) (ξ : ℝ) :
    deriv (deriv (genMkdvSnProfile a b)) ξ - a * genMkdvSnProfile a b ξ +
      b * genMkdvSnProfile a b ξ ^ 3 = 0 := by
  rcases hb2.eq_or_lt with rfl | hblt
  · have hdp0 : deltaPlus a 0 = 0 := by
      dsimp [deltaPlus]
      rw [mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg ha, add_neg_cancel]
    have hfun : genMkdvSnProfile a 0 = fun _ ↦ 0 := by
      ext y
      simp [genMkdvSnProfile_of_nonpos a le_rfl, hdp0]
    simp [hfun]
  · obtain ⟨hdisc, hdp, hdm, _⟩ := delta_signs_of_neg ha hb1 hblt
    set k := √(snModulusParam a b)
    set ω := √(-deltaMinus a b / 2)
    set A := (2 / deltaMinus a b) * √(b / deltaPlus a b)
    have hfn : genMkdvSnProfile a b = fun y ↦ A * jacobiSnExt k (ω * y) :=
      funext (genMkdvSnProfile_of_nonpos a hb2)
    rw [hfn, deriv_deriv_const_mul_comp_mul (contDiff_jacobiSnExt k), deriv_deriv_jacobiSnExt]
    have hm_nn : 0 ≤ snModulusParam a b := by
      rw [snModulusParam_def]
      exact div_nonneg_of_nonpos hdp.le hdm.le
    have hk_sq : k ^ 2 = deltaPlus a b / deltaMinus a b := Real.sq_sqrt hm_nn
    have hω_sq : ω ^ 2 = -deltaMinus a b / 2 := Real.sq_sqrt (by linarith)
    have hA_sq : A ^ 2 = -2 / deltaMinus a b :=
      genMkdv_amp_sq hdisc hdp.ne hdm.ne (div_nonneg_of_nonpos hblt.le hdp.le)
    have hcoef1 : -(1 + k ^ 2) * ω ^ 2 = a := by
      rw [hk_sq, hω_sq]
      have hsum := deltaPlus_add_deltaMinus a b
      field_simp [hdm.ne]
      linarith
    have hcoef2 : 2 * k ^ 2 * ω ^ 2 = -b * A ^ 2 := by
      rw [hk_sq, hω_sq, hA_sq]
      have hmul := deltaPlus_mul_deltaMinus hdisc
      field_simp [hdm.ne]
      linarith
    set S := jacobiSnExt k (ω * ξ)
    calc
      A * ω ^ 2 * (-(1 + k ^ 2) * S + 2 * k ^ 2 * S ^ 3) - a * (A * S) + b * (A * S) ^ 3
        = (-(1 + k ^ 2) * ω ^ 2 - a) * (A * S) +
            (2 * k ^ 2 * ω ^ 2 + b * A ^ 2) * (A * S ^ 3) := by ring
      _ = (a - a) * (A * S) + (-b * A ^ 2 + b * A ^ 2) * (A * S ^ 3) := by rw [hcoef1, hcoef2]
      _ = 0 := by ring

/-- In the imaginary-modulus `sd` regime `0 < b` (for arbitrary `a : ℝ`), `genMkdvSnProfile a b`
solves the Duffing ODE `f'' - a f + b f^3 = 0` (Eq. 21). -/
theorem genMkdvSnProfile_satisfies_duffingODE_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    deriv (deriv (genMkdvSnProfile a b)) ξ - a * genMkdvSnProfile a b ξ +
      b * genMkdvSnProfile a b ξ ^ 3 = 0 := by
  obtain ⟨hdisc, hdp, hdm⟩ := delta_signs_of_pos a hb
  set mp := -snModulusParam a b
  set ω := √(-deltaMinus a b / 2)
  set A := (2 / deltaMinus a b) * √(b / deltaPlus a b)
  have hmp_pos : 0 < mp := neg_pos.mpr (snModulusParam_neg_of_pos a hb)
  have hfn : genMkdvSnProfile a b = fun y ↦ A * jacobiSdNegParam mp (ω * y) :=
    funext (genMkdvSnProfile_of_pos a hb)
  rw [hfn, deriv_deriv_const_mul_comp_mul (contDiff_jacobiSdNegParam hmp_pos.le),
    deriv_deriv_jacobiSdNegParam hmp_pos.le]
  have hω_sq : ω ^ 2 = -deltaMinus a b / 2 := Real.sq_sqrt (by linarith)
  have hA_sq : A ^ 2 = -2 / deltaMinus a b :=
    genMkdv_amp_sq hdisc.le hdp.ne' hdm.ne (div_nonneg hb.le hdp.le)
  have hmp_eq : mp = -(deltaPlus a b / deltaMinus a b) := by simp [mp, snModulusParam_def]
  have hcoef1 : -(1 - mp) * ω ^ 2 = a := by
    rw [hmp_eq, hω_sq]
    have hsum := deltaPlus_add_deltaMinus a b
    field_simp [hdm.ne]
    linarith
  have hcoef2 : -2 * mp * ω ^ 2 = -b * A ^ 2 := by
    rw [hmp_eq, hω_sq, hA_sq]
    have hmul := deltaPlus_mul_deltaMinus hdisc.le
    field_simp [hdm.ne]
    linarith
  set Y := jacobiSdNegParam mp (ω * ξ)
  calc
    A * ω ^ 2 * (-(1 - mp) * Y - 2 * mp * Y ^ 3) - a * (A * Y) + b * (A * Y) ^ 3
      = (-(1 - mp) * ω ^ 2 - a) * (A * Y) + (-2 * mp * ω ^ 2 + b * A ^ 2) * (A * Y ^ 3) := by
        ring
    _ = (a - a) * (A * Y) + (-b * A ^ 2 + b * A ^ 2) * (A * Y ^ 3) := by rw [hcoef1, hcoef2]
    _ = 0 := by ring

/-- Travelling-wave solution of the generalized mKdV equation (Eq. 9) via `genMkdvSnProfile` in
the classical `sn` regime `c / β < 0`, `-(c / β)^2 / 2 ≤ α / (3 β) ≤ 0` (Eq. 26). -/
theorem genMkdvSnSoliton_isGenMKdVSolution_of_neg {α β c : ℝ} (hβ : β ≠ 0) (hcb : c / β < 0)
    (hdisc : -(c / β) ^ 2 / 2 ≤ α / (3 * β)) (hαβ : α / (3 * β) ≤ 0) :
    IsGenMKdVSolution α β (travellingWave (genMkdvSnProfile (c / β) (α / (3 * β))) c) :=
  isGenMKdVSolution_travellingWave_of_duffingODE
    (contDiff_genMkdvSnProfile (c / β) (α / (3 * β))) hβ
    (genMkdvSnProfile_satisfies_duffingODE_of_nonpos hcb hdisc hαβ)

/-- Travelling-wave solution of the generalized mKdV equation (Eq. 9) via `genMkdvSnProfile` in
the imaginary-modulus `sd` regime `0 < α / (3 β)` for every wave speed `c : ℝ`. -/
theorem genMkdvSnSoliton_isGenMKdVSolution_of_pos {α β : ℝ} (hβ : β ≠ 0)
    (hαβ : 0 < α / (3 * β)) (c : ℝ) :
    IsGenMKdVSolution α β (travellingWave (genMkdvSnProfile (c / β) (α / (3 * β))) c) :=
  isGenMKdVSolution_travellingWave_of_duffingODE
    (contDiff_genMkdvSnProfile (c / β) (α / (3 * β))) hβ
    (genMkdvSnProfile_satisfies_duffingODE_of_pos (c / β) hαβ)

/-! ### Hyperbolic limit `m = 1` and generalized mKdV kink / anti-kink solitons (Eqs. 27–30) -/

/-- Modulus-one characterization for `snModulusParam`: when `a ≠ 0` and `0 ≤ a^2 + 2 b`,
`m = 1 ↔ a^2 + 2 b = 0`. -/
theorem snModulusParam_eq_one_iff {a b : ℝ} (ha : a ≠ 0) (hdisc : 0 ≤ a ^ 2 + 2 * b) :
    snModulusParam a b = 1 ↔ a ^ 2 + 2 * b = 0 := by
  rw [snModulusParam_def]
  by_cases hdm : deltaMinus a b = 0
  · have hsqrt : √(a ^ 2 + 2 * b) = a := by dsimp [deltaMinus] at hdm; linarith
    have hdisj : a ^ 2 + 2 * b = a ^ 2 :=
      calc a ^ 2 + 2 * b = √(a ^ 2 + 2 * b) ^ 2 := (Real.sq_sqrt hdisc).symm
        _ = a ^ 2 := by rw [hsqrt]
    rw [hdm, div_zero]
    constructor
    · intro h; norm_num at h
    · intro h; rw [h] at hdisj; exact absurd hdisj.symm (pow_ne_zero 2 ha)
  · rw [div_eq_one_iff_eq hdm]
    constructor
    · intro h
      have hsq0 : √(a ^ 2 + 2 * b) = 0 := by dsimp [deltaPlus, deltaMinus] at h; linarith
      rw [← Real.sq_sqrt hdisc, hsq0, sq, mul_zero]
    · intro h
      dsimp [deltaPlus, deltaMinus]
      rw [h, Real.sqrt_zero, add_zero, sub_zero]

/-- Speed constraint at `m = 1` (Eq. 27): for `β ≠ 0`, `c ≠ 0`, and `0 ≤ (c/β)^2 + 2α/(3β)`,
`snModulusParam (c / β) (α / (3 * β)) = 1 ↔ c^2 = -(2 / 3) * α * β`. -/
theorem genMkdv_critical_speed_sq_iff {α β c : ℝ} (hβ : β ≠ 0) (hc : c ≠ 0)
    (hdisc : 0 ≤ (c / β) ^ 2 + 2 * (α / (3 * β))) :
    snModulusParam (c / β) (α / (3 * β)) = 1 ↔ c ^ 2 = -(2 / 3 : ℝ) * α * β := by
  rw [snModulusParam_eq_one_iff (div_ne_zero hc hβ) hdisc]
  have hmul : β ^ 2 * ((c / β) ^ 2 + 2 * (α / (3 * β))) = c ^ 2 + (2 / 3 : ℝ) * α * β := by
    field_simp [hβ]
  constructor
  · intro h; have h1 : β ^ 2 * ((c / β) ^ 2 + 2 * (α / (3 * β))) = 0 := by rw [h, mul_zero]
    linarith
  · intro h; have h3 : β ^ 2 * ((c / β) ^ 2 + 2 * (α / (3 * β))) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hβ)

/-- Complex equivalence for the `m = 1` speed relation (Eq. 27):
`c^2 = -(2 / 3) α β ↔ (c : ℂ)^2 = -((2 / 3) α β : ℂ)`. -/
theorem genMkdv_critical_speed_complex_sq_iff (α β c : ℝ) :
    c ^ 2 = -(2 / 3 : ℝ) * α * β ↔ (c : ℂ) ^ 2 = -(((2 / 3 : ℝ) * α * β : ℝ) : ℂ) := by
  have hrew : ((-(2 / 3 : ℝ) * α * β : ℝ) : ℂ) = -(((2 / 3 : ℝ) * α * β : ℝ) : ℂ) := by
    push_cast; ring
  constructor
  · intro h
    have hc : (c : ℂ) ^ 2 = ((-(2 / 3 : ℝ) * α * β : ℝ) : ℂ) := by exact_mod_cast h
    rwa [← hrew]
  · intro h
    rw [← hrew] at h
    exact_mod_cast h

/-- Complex `i √((2 / 3) α β)` representation of the negative critical speed for `α * β < 0`
(Eq. 27). -/
theorem genMkdv_critical_speed_eq_I_mul_cpow {α β : ℝ} (hαβ : α * β < 0) :
    (-(√(-(2 / 3 : ℝ) * α * β)) : ℂ) =
      Complex.I * (((2 / 3 : ℝ) * α * β : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  have hneg : (2 / 3 : ℝ) * α * β ≤ 0 := by linarith
  have hnonneg : 0 ≤ -((2 / 3 : ℝ) * α * β) := by linarith
  rw [Complex.ofReal_cpow_of_nonpos hneg]
  have hr : -(((2 / 3 : ℝ) * α * β : ℝ) : ℂ) = ((-((2 / 3 : ℝ) * α * β) : ℝ) : ℂ) := by
    push_cast; ring
  have hpow : ((-((2 / 3 : ℝ) * α * β) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (((-((2 / 3 : ℝ) * α * β)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow hnonneg (1 / 2 : ℝ)).symm
  have h1 : (-(((2 / 3 : ℝ) * α * β : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((√(-(2 / 3 : ℝ) * α * β) : ℝ) : ℂ) := by
    rw [hr, hpow, ← Real.sqrt_eq_rpow]
    congr 2; ring
  have hexp : Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [h1, hexp]
  calc
    (-(√(-(2 / 3 : ℝ) * α * β) : ℝ) : ℂ)
      = Complex.I ^ 2 * (√(-(2 / 3 : ℝ) * α * β) : ℂ) := by rw [Complex.I_sq]; ring
    _ = Complex.I * ((√(-(2 / 3 : ℝ) * α * β) : ℂ) * Complex.I) := by ring

/-- Repaired generalized mKdV kink soliton profile (Eqs. 28–30):
`f_g(ξ) = (-6 β / α)^(1/4) tanh((-α / (6 β))^(1/4) ξ)`. -/
noncomputable def genMkdvKinkProfile (α β ξ : ℝ) : ℝ :=
  (-6 * β / α) ^ (1 / 4 : ℝ) * Real.tanh ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ)

/-- Unfolding identity for `genMkdvKinkProfile`. -/
theorem genMkdvKinkProfile_def (α β ξ : ℝ) :
    genMkdvKinkProfile α β ξ =
      (-6 * β / α) ^ (1 / 4 : ℝ) * Real.tanh ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ) :=
  (rfl)

/-- Value of `genMkdvKinkProfile` at zero. -/
@[simp]
theorem genMkdvKinkProfile_zero (α β : ℝ) : genMkdvKinkProfile α β 0 = 0 := by
  simp [genMkdvKinkProfile_def]

/-- Odd parity of `genMkdvKinkProfile`: `f(-ξ) = -f(ξ)`. -/
theorem genMkdvKinkProfile_neg (α β ξ : ℝ) :
    genMkdvKinkProfile α β (-ξ) = -genMkdvKinkProfile α β ξ := by
  simp [genMkdvKinkProfile_def, Real.tanh_neg]

/-- Global smoothness of `genMkdvKinkProfile α β` for all `α β : ℝ`. -/
theorem contDiff_genMkdvKinkProfile (α β : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (genMkdvKinkProfile α β) := by
  rw [show genMkdvKinkProfile α β =
      fun ξ ↦ (-6 * β / α) ^ (1 / 4 : ℝ) * Real.tanh ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ) from
    funext (genMkdvKinkProfile_def α β)]
  exact contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))

private lemma opp_sign_rpow_facts {α β : ℝ} (hαβ : α * β < 0) :
    α ≠ 0 ∧ β ≠ 0 ∧ 0 < -6 * β / α ∧ 0 < -α / (6 * β) ∧
      (-6 * β / α) ^ (1 / 4 : ℝ) * (-α / (6 * β)) ^ (1 / 4 : ℝ) = 1 := by
  have hα : α ≠ 0 := fun h ↦ by simp [h] at hαβ
  have hβ : β ≠ 0 := fun h ↦ by simp [h] at hαβ
  have h1 : 0 < -6 * β / α := by
    rw [show -6 * β / α = (-6 * (α * β)) / α ^ 2 by field_simp [hα]]
    exact div_pos (by linarith) (sq_pos_iff.mpr hα)
  have h2 : 0 < -α / (6 * β) := by
    rw [show -α / (6 * β) = (-(α * β)) / (6 * β ^ 2) by field_simp [hβ]]
    exact div_pos (by linarith) (by positivity)
  have hmul : (-6 * β / α) * (-α / (6 * β)) = 1 := by field_simp [hα, hβ]
  have hprod : (-6 * β / α) ^ (1 / 4 : ℝ) * (-α / (6 * β)) ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.mul_rpow h1.le h2.le, hmul, Real.one_rpow]
  exact ⟨hα, hβ, h1, h2, hprod⟩

private lemma critical_speed_div_beta {α β : ℝ} (hαβ : α * β < 0) :
    let c := -(β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    c / β = -√(-2 * α / (3 * β)) := by
  intro c
  obtain ⟨_, hβ, _, h2, _⟩ := opp_sign_rpow_facts hαβ
  have hpos : 0 < -2 * α / (3 * β) := by
    rw [show -2 * α / (3 * β) = 4 * (-α / (6 * β)) by field_simp [hβ]; ring]
    positivity
  have h1 : c / β = -(√(-(2 / 3 : ℝ) * α * β) / |β|) := by
    dsimp [c]; field_simp [hβ, abs_ne_zero.mpr hβ]
  rw [h1, ← Real.sqrt_sq (abs_pos.mpr hβ).le, ← Real.sqrt_div (by linarith), sq_abs]
  congr 2; field_simp [hβ]

/-- At the `m = 1` limit `c = -(β / |β|) √(-(2/3) α β)` for `α β < 0`, `genMkdvSnProfile` reduces
via `jacobiSnExt_one_modulus` to `-genMkdvKinkProfile α β`. -/
theorem genMkdvSnProfile_eq_neg_genMkdvKinkProfile {α β : ℝ} (hαβ : α * β < 0) (ξ : ℝ) :
    let c := -(β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    genMkdvSnProfile (c / β) (α / (3 * β)) ξ = -genMkdvKinkProfile α β ξ := by
  intro c
  obtain ⟨hα, hβ, h1, h2, hprod⟩ := opp_sign_rpow_facts hαβ
  set a := c / β
  set b := α / (3 * β)
  have ha_eq : a = -√(-2 * α / (3 * β)) := critical_speed_div_beta hαβ
  have hpos_r : 0 < -2 * α / (3 * β) := by
    rw [show -2 * α / (3 * β) = 4 * (-α / (6 * β)) by field_simp [hβ]; ring]
    positivity
  have hb_neg : b < 0 := by
    have h4 : b = -(1 / 2) * (-2 * α / (3 * β)) := by dsimp [b]; field_simp [hβ]
    linarith
  have ha_neg : a < 0 := by rw [ha_eq, neg_lt_zero]; exact Real.sqrt_pos.mpr hpos_r
  have hdisc0 : a ^ 2 + 2 * b = 0 := by
    rw [ha_eq, neg_sq, Real.sq_sqrt hpos_r.le]; dsimp [b]; field_simp [hβ]; ring
  have hdp : deltaPlus a b = a := by simp [deltaPlus_def, hdisc0]
  have hdm : deltaMinus a b = a := by simp [deltaMinus_def, hdisc0]
  have hm : snModulusParam a b = 1 := by simp [snModulusParam_def, hdp, hdm, div_self ha_neg.ne]
  have ha2_eq : -a / 2 = √(-α / (6 * β)) := by
    calc
      -a / 2 = √(-2 * α / (3 * β)) / √4 := by rw [ha_eq, neg_neg, sqrt_four]
      _ = √((-2 * α / (3 * β)) / 4) := (Real.sqrt_div hpos_r.le 4).symm
      _ = √(-α / (6 * β)) := by congr 1; field_simp [hβ]; ring
  have hω : √(-deltaMinus a b / 2) = (-α / (6 * β)) ^ (1 / 4 : ℝ) := by
    rw [hdm, ha2_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h2.le]; norm_num
  have hA : (2 / deltaMinus a b) * √(b / deltaPlus a b) = -((-6 * β / α) ^ (1 / 4 : ℝ)) := by
    rw [hdm, hdp]
    have hb_a : b / a = -a / 2 := by
      have h1' : 2 * b = -a ^ 2 := by linarith
      field_simp [ha_neg.ne]; linarith
    rw [hb_a, ha2_eq]
    have hneg_a : -a = 2 * √(-α / (6 * β)) := by linarith [ha2_eq]
    have hprod_rt : √(-6 * β / α) * √(-α / (6 * β)) = 1 := by
      rw [← Real.sqrt_mul h1.le, show (-6 * β / α) * (-α / (6 * β)) = 1 by field_simp [hα, hβ],
        Real.sqrt_one]
    have h2_a : 2 / a = -(√(-6 * β / α)) := by
      calc
        2 / a = -(2 / (-a)) := by field_simp [ha_neg.ne]
        _ = -(2 / (2 * √(-α / (6 * β)))) := by rw [hneg_a]
        _ = -(√(-α / (6 * β)))⁻¹ := by rw [← one_div]; ring
        _ = -(√(-6 * β / α)) := by congr 1; exact (eq_inv_of_mul_eq_one_left hprod_rt).symm
    have h_inv_rt : √(√(-α / (6 * β))) * √(-6 * β / α) = (-6 * β / α) ^ (1 / 4 : ℝ) := by
      have hs1 : √(√(-α / (6 * β))) = (-α / (6 * β)) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h2.le]; norm_num
      have hs2 : √(-6 * β / α) = (-6 * β / α) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hinv : (-α / (6 * β)) ^ (1 / 4 : ℝ) = ((-6 * β / α) ^ (1 / 4 : ℝ))⁻¹ :=
        eq_inv_of_mul_eq_one_right hprod
      have hpos_p : (0 : ℝ) < (-6 * β / α) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1 _
      have hsq_p : ((-6 * β / α) ^ (1 / 4 : ℝ)) ^ 2 = (-6 * β / α) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]; norm_num
      rw [hs1, hs2, hinv, ← hsq_p, sq, ← mul_assoc, inv_mul_cancel₀ hpos_p.ne', one_mul]
    rw [h2_a, show -√(-6 * β / α) * √(√(-α / (6 * β))) =
      -(√(√(-α / (6 * β))) * √(-6 * β / α)) by ring, h_inv_rt]
  rw [genMkdvSnProfile_of_nonpos a hb_neg.le, hm, Real.sqrt_one, jacobiSnExt_one_modulus,
    hA, hω, genMkdvKinkProfile_def]
  ring

private lemma scaled_tanh_second_deriv {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    let A := r⁻¹ ^ (1 / 4 : ℝ)
    let κ := r ^ (1 / 4 : ℝ)
    deriv (deriv (fun y ↦ A * Real.tanh (κ * y))) ξ =
      -2 * √r * (A * Real.tanh (κ * ξ)) + 2 * r * (A * Real.tanh (κ * ξ)) ^ 3 := by
  intro A κ
  have hd1 : deriv (fun y ↦ A * Real.tanh (κ * y)) =
      fun y ↦ A * κ * (1 - Real.tanh (κ * y) ^ 2) := by
    ext y
    have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ y := by
      simpa using (hasDerivAt_id y).const_mul κ
    have ht : HasDerivAt Real.tanh (1 - Real.tanh (κ * y) ^ 2) (κ * y) := by
      refine (Real.hasDerivAt_tanh (κ * y)).congr_deriv ?_
      rw [Real.one_sub_tanh_sq]
    exact (((ht.comp y hlin).const_mul A).congr_deriv (by ring)).deriv
  rw [hd1]
  have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul κ
  have ht : HasDerivAt (fun y ↦ Real.tanh (κ * y)) (κ * (1 - Real.tanh (κ * ξ) ^ 2)) ξ := by
    refine ((Real.hasDerivAt_tanh (κ * ξ)).comp ξ hlin).congr_deriv ?_
    rw [← Real.one_sub_tanh_sq]; ring
  have hd2 : HasDerivAt (fun y ↦ A * κ * (1 - Real.tanh (κ * y) ^ 2))
      (A * κ * -(2 * Real.tanh (κ * ξ) * (κ * (1 - Real.tanh (κ * ξ) ^ 2)))) ξ :=
    (((ht.fun_pow 2).const_sub 1).const_mul (A * κ)).congr_deriv (by ring)
  have hAκ : A * κ = 1 := by
    dsimp [A, κ]
    rw [← Real.mul_rpow (inv_nonneg.mpr hr.le) hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow]
  have hκ2 : κ ^ 2 = √r := by
    dsimp [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.sqrt_eq_rpow]; norm_num
  have hκ4 : κ ^ 4 = r := by
    dsimp [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  rw [hd2.deriv, ← hκ2, ← hκ4]
  set T := Real.tanh (κ * ξ)
  have hT : κ * (A * T) = T := by rw [← mul_assoc, mul_comm κ A, hAκ, one_mul]
  calc
    A * κ * -(2 * T * (κ * (1 - T ^ 2))) = -2 * κ * T + 2 * κ * T ^ 3 := by rw [hAκ]; ring
    _ = -2 * κ * (κ * (A * T)) + 2 * κ * (κ * (A * T)) ^ 3 := by rw [hT]
    _ = -2 * κ ^ 2 * (A * T) + 2 * κ ^ 4 * (A * T) ^ 3 := by ring

/-- The generalized mKdV kink profile `genMkdvKinkProfile α β` solves the Duffing ODE (Eq. 21)
at the critical speed `c = -(β / |β|) √(-(2 / 3) α β)` for all `α β < 0`. -/
theorem genMkdvKinkProfile_satisfies_duffingODE {α β : ℝ} (hαβ : α * β < 0) (ξ : ℝ) :
    let c := -(β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    deriv (deriv (genMkdvKinkProfile α β)) ξ - (c / β) * genMkdvKinkProfile α β ξ +
      (α / (3 * β)) * genMkdvKinkProfile α β ξ ^ 3 = 0 := by
  intro c
  obtain ⟨hα, hβ, _, hr, _⟩ := opp_sign_rpow_facts hαβ
  have hinv : (-α / (6 * β))⁻¹ = -6 * β / α := by field_simp [hα, hβ]
  have hfn : genMkdvKinkProfile α β =
      fun y ↦ (-α / (6 * β))⁻¹ ^ (1 / 4 : ℝ) * Real.tanh ((-α / (6 * β)) ^ (1 / 4 : ℝ) * y) :=
    funext fun y ↦ by rw [genMkdvKinkProfile_def, hinv]
  rw [hfn, scaled_tanh_second_deriv hr]
  have hcb : c / β = -2 * √(-α / (6 * β)) := by
    rw [critical_speed_div_beta hαβ, show -2 * α / (3 * β) = 4 * (-α / (6 * β)) by
      field_simp [hβ]; ring, Real.sqrt_mul (by norm_num), sqrt_four]
    ring
  have hb_val : α / (3 * β) = -2 * (-α / (6 * β)) := by field_simp [hβ]; ring
  rw [hcb, hb_val]
  ring

private lemma deriv_deriv_neg_eq (f : ℝ → ℝ) (ξ : ℝ) :
    deriv (deriv (fun y ↦ -f y)) ξ = -deriv (deriv f) ξ := by
  rw [show deriv (fun y ↦ -f y) = fun y ↦ -deriv f y from funext fun _ ↦ deriv.neg]
  exact deriv.neg

/-- The anti-kink profile `-genMkdvKinkProfile α β` also solves the Duffing ODE (Eq. 21) at
`c = -(β / |β|) √(-(2 / 3) α β)` for all `α β < 0`. -/
theorem neg_genMkdvKinkProfile_satisfies_duffingODE {α β : ℝ} (hαβ : α * β < 0) (ξ : ℝ) :
    let c := -(β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    deriv (deriv (fun y ↦ -genMkdvKinkProfile α β y)) ξ -
      (c / β) * (-genMkdvKinkProfile α β ξ) +
      (α / (3 * β)) * (-genMkdvKinkProfile α β ξ) ^ 3 = 0 := by
  intro c
  rw [deriv_deriv_neg_eq]
  have h := genMkdvKinkProfile_satisfies_duffingODE hαβ ξ
  dsimp only at h
  linarith

/-- The generalized mKdV kink soliton solves `IsGenMKdVSolution α β` (Eq. 9) for all `α β < 0`
at speed `c = -(β / |β|) √(-(2 / 3) α β)`. -/
theorem genMkdvKink_isGenMKdVSolution {α β : ℝ} (hαβ : α * β < 0) :
    let c := -(β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    IsGenMKdVSolution α β (travellingWave (genMkdvKinkProfile α β) c) :=
  isGenMKdVSolution_travellingWave_of_duffingODE (contDiff_genMkdvKinkProfile α β)
    (opp_sign_rpow_facts hαβ).2.1 (genMkdvKinkProfile_satisfies_duffingODE hαβ)

/-- The generalized mKdV anti-kink soliton solves `IsGenMKdVSolution α β` (Eq. 9) for all
`α β < 0` at speed `c = -(β / |β|) √(-(2 / 3) α β)`. -/
theorem genMkdvAntiKink_isGenMKdVSolution {α β : ℝ} (hαβ : α * β < 0) :
    let c := -(β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    IsGenMKdVSolution α β (travellingWave (fun ξ ↦ -genMkdvKinkProfile α β ξ) c) :=
  isGenMKdVSolution_travellingWave_of_duffingODE (contDiff_genMkdvKinkProfile α β).neg
    (opp_sign_rpow_facts hαβ).2.1 (neg_genMkdvKinkProfile_satisfies_duffingODE hαβ)

/-- Asymptotic limit of the generalized mKdV kink soliton as `ξ → +∞`. -/
theorem tendsto_genMkdvKinkProfile_atTop {α β : ℝ} (hαβ : α * β < 0) :
    Tendsto (genMkdvKinkProfile α β) atTop (nhds ((-6 * β / α) ^ (1 / 4 : ℝ))) := by
  have hκ : 0 < (-α / (6 * β)) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (opp_sign_rpow_facts hαβ).2.2.2.1 _
  have htanh := Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)
  rw [show genMkdvKinkProfile α β = fun ξ ↦
      (-6 * β / α) ^ (1 / 4 : ℝ) * Real.tanh ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ) from
    funext (genMkdvKinkProfile_def α β)]
  simpa using htanh.const_mul ((-6 * β / α) ^ (1 / 4 : ℝ))

/-- Asymptotic limit of the generalized mKdV kink soliton as `ξ → -∞`. -/
theorem tendsto_genMkdvKinkProfile_atBot {α β : ℝ} (hαβ : α * β < 0) :
    Tendsto (genMkdvKinkProfile α β) atBot (nhds (-((-6 * β / α) ^ (1 / 4 : ℝ)))) := by
  have hκ : 0 < (-α / (6 * β)) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (opp_sign_rpow_facts hαβ).2.2.2.1 _
  have htanh := Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ)
  rw [show genMkdvKinkProfile α β = fun ξ ↦
      (-6 * β / α) ^ (1 / 4 : ℝ) * Real.tanh ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ) from
    funext (genMkdvKinkProfile_def α β)]
  simpa using htanh.const_mul ((-6 * β / α) ^ (1 / 4 : ℝ))

/-- Explicit specialization of `genMkdvKinkProfile` at `α = -2, β = 2` (Eq. 30 repaired):
`6^(1/4) tanh(ξ / 6^(1/4))`. -/
theorem genMkdvKinkProfile_neg_two_two (ξ : ℝ) :
    genMkdvKinkProfile (-2) 2 ξ =
      (6 : ℝ) ^ (1 / 4 : ℝ) * Real.tanh (ξ / (6 : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [genMkdvKinkProfile_def]
  have h1 : (-6 * (2 : ℝ) / (-2 : ℝ)) = 6 := by norm_num
  have h2 : (-(-2 : ℝ) / (6 * (2 : ℝ))) = 6⁻¹ := by norm_num
  rw [h1, h2, Real.inv_rpow (by norm_num), inv_mul_eq_div]

/-- At `α = -2, β = 2` and `c = -√(8 / 3)`, `6^(1/4) tanh((x - c t) / 6^(1/4))` solves
`IsGenMKdVSolution (-2) 2` (Eq. 30 repaired). -/
theorem genMkdvKink_neg_two_two_isGenMKdVSolution :
    IsGenMKdVSolution (-2) 2
      (travellingWave (fun ξ ↦ (6 : ℝ) ^ (1 / 4 : ℝ) * Real.tanh (ξ / (6 : ℝ) ^ (1 / 4 : ℝ)))
        (-√(8 / 3 : ℝ))) := by
  have h := genMkdvKink_isGenMKdVSolution (α := -2) (β := 2) (by norm_num)
  dsimp only at h
  have hc : -((2 : ℝ) / |(2 : ℝ)|) * √(-(2 / 3 : ℝ) * (-2) * 2) = -√(8 / 3 : ℝ) := by norm_num
  convert h using 2
  · exact (funext genMkdvKinkProfile_neg_two_two).symm
  · exact hc.symm

/-- At `α = -2, β = 2` and `c = -√(8 / 3)`, the anti-kink `-6^(1/4) tanh((x - c t) / 6^(1/4))`
also solves `IsGenMKdVSolution (-2) 2`. -/
theorem genMkdvAntiKink_neg_two_two_isGenMKdVSolution :
    IsGenMKdVSolution (-2) 2
      (travellingWave
        (fun ξ ↦ -((6 : ℝ) ^ (1 / 4 : ℝ) * Real.tanh (ξ / (6 : ℝ) ^ (1 / 4 : ℝ))))
        (-√(8 / 3 : ℝ))) := by
  have h := genMkdvAntiKink_isGenMKdVSolution (α := -2) (β := 2) (by norm_num)
  dsimp only at h
  have hc : -((2 : ℝ) / |(2 : ℝ)|) * √(-(2 / 3 : ℝ) * (-2) * 2) = -√(8 / 3 : ℝ) := by norm_num
  convert h using 2
  · exact funext fun ξ ↦ by rw [genMkdvKinkProfile_neg_two_two]
  · exact hc.symm

/-- Singular tangent branch for the positive-`c / β` critical speed (Eqs. 28–30 repaired):
`(-6 β / α)^(1/4) tan((-α / (6 β))^(1/4) ξ)`. -/
noncomputable def genMkdvTanProfile (α β ξ : ℝ) : ℝ :=
  (-6 * β / α) ^ (1 / 4 : ℝ) * Real.tan ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ)

/-- Unfolding identity for `genMkdvTanProfile`. -/
theorem genMkdvTanProfile_def (α β ξ : ℝ) :
    genMkdvTanProfile α β ξ =
      (-6 * β / α) ^ (1 / 4 : ℝ) * Real.tan ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ) :=
  (rfl)

private lemma hasDerivAt_tan_sq {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 + Real.tan x ^ 2) x := by
  refine (Real.hasDerivAt_tan hcos).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
    Real.cos_sq_add_sin_sq]

private lemma scaled_tan_deriv_eventuallyEq {A κ ξ : ℝ} (hcos : Real.cos (κ * ξ) ≠ 0) :
    deriv (fun y ↦ A * Real.tan (κ * y)) =ᶠ[nhds ξ]
      fun y ↦ A * κ * (1 + Real.tan (κ * y) ^ 2) := by
  have hcont : Continuous fun y : ℝ ↦ Real.cos (κ * y) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  filter_upwards [hcont.continuousAt.eventually_ne hcos] with y hy
  have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ y := by
    simpa using (hasDerivAt_id y).const_mul κ
  exact ((((hasDerivAt_tan_sq hy).comp y hlin).const_mul A).congr_deriv (by ring)).deriv

private lemma scaled_tan_second_deriv {r ξ : ℝ} (hr : 0 < r)
    (hcos : Real.cos (r ^ (1 / 4 : ℝ) * ξ) ≠ 0) :
    let A := r⁻¹ ^ (1 / 4 : ℝ)
    let κ := r ^ (1 / 4 : ℝ)
    deriv (deriv (fun y ↦ A * Real.tan (κ * y))) ξ =
      2 * √r * (A * Real.tan (κ * ξ)) + 2 * r * (A * Real.tan (κ * ξ)) ^ 3 := by
  intro A κ
  rw [(scaled_tan_deriv_eventuallyEq hcos).deriv_eq]
  have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul κ
  have ht : HasDerivAt (fun y ↦ Real.tan (κ * y)) (κ * (1 + Real.tan (κ * ξ) ^ 2)) ξ :=
    ((hasDerivAt_tan_sq hcos).comp ξ hlin).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y ↦ A * κ * (1 + Real.tan (κ * y) ^ 2))
      (A * κ * (2 * Real.tan (κ * ξ) * (κ * (1 + Real.tan (κ * ξ) ^ 2)))) ξ :=
    (((ht.fun_pow 2).const_add 1).const_mul (A * κ)).congr_deriv (by ring)
  have hAκ : A * κ = 1 := by
    dsimp [A, κ]
    rw [← Real.mul_rpow (inv_nonneg.mpr hr.le) hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow]
  have hκ2 : κ ^ 2 = √r := by
    dsimp [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.sqrt_eq_rpow]; norm_num
  have hκ4 : κ ^ 4 = r := by
    dsimp [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  rw [hd2.deriv, ← hκ2, ← hκ4]
  set T := Real.tan (κ * ξ)
  have hT : κ * (A * T) = T := by rw [← mul_assoc, mul_comm κ A, hAκ, one_mul]
  calc
    A * κ * (2 * T * (κ * (1 + T ^ 2))) = 2 * κ * T + 2 * κ * T ^ 3 := by rw [hAκ]; ring
    _ = 2 * κ * (κ * (A * T)) + 2 * κ * (κ * (A * T)) ^ 3 := by rw [hT]
    _ = 2 * κ ^ 2 * (A * T) + 2 * κ ^ 4 * (A * T) ^ 3 := by ring

/-- Away from poles `cos((-α / (6 β))^(1/4) ξ) = 0`, `genMkdvTanProfile α β` solves the
Duffing ODE (Eq. 21) at the positive-`c / β` critical speed `c = (β / |β|) √(-(2 / 3) α β)`. -/
theorem genMkdvTanProfile_satisfies_duffingODE {α β ξ : ℝ} (hαβ : α * β < 0)
    (hcos : Real.cos ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ) ≠ 0) :
    let c := (β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    deriv (deriv (genMkdvTanProfile α β)) ξ - (c / β) * genMkdvTanProfile α β ξ +
      (α / (3 * β)) * genMkdvTanProfile α β ξ ^ 3 = 0 := by
  intro c
  obtain ⟨hα, hβ, _, hr, _⟩ := opp_sign_rpow_facts hαβ
  have hinv : (-α / (6 * β))⁻¹ = -6 * β / α := by field_simp [hα, hβ]
  have hfn : genMkdvTanProfile α β =
      fun y ↦ (-α / (6 * β))⁻¹ ^ (1 / 4 : ℝ) * Real.tan ((-α / (6 * β)) ^ (1 / 4 : ℝ) * y) :=
    funext fun y ↦ by rw [genMkdvTanProfile_def, hinv]
  rw [hfn, scaled_tan_second_deriv hr hcos]
  have hcb : c / β = 2 * √(-α / (6 * β)) := by
    have hneg_c : c / β = -(-(β / |β|) * √(-(2 / 3 : ℝ) * α * β) / β) := by dsimp [c]; ring
    rw [hneg_c, critical_speed_div_beta hαβ, neg_neg,
      show -2 * α / (3 * β) = 4 * (-α / (6 * β)) by field_simp [hβ]; ring,
      Real.sqrt_mul (by norm_num), sqrt_four]
  have hb_val : α / (3 * β) = -2 * (-α / (6 * β)) := by field_simp [hβ]; ring
  rw [hcb, hb_val]
  ring

/-- Away from poles `cos((-α / (6 β))^(1/4) ξ) = 0`, the negated tangent branch
`-genMkdvTanProfile α β` also solves the Duffing ODE (Eq. 21) at the positive-`c / β` critical
speed `c = (β / |β|) √(-(2 / 3) α β)`. -/
theorem neg_genMkdvTanProfile_satisfies_duffingODE {α β ξ : ℝ} (hαβ : α * β < 0)
    (hcos : Real.cos ((-α / (6 * β)) ^ (1 / 4 : ℝ) * ξ) ≠ 0) :
    let c := (β / |β|) * √(-(2 / 3 : ℝ) * α * β)
    deriv (deriv (fun y ↦ -genMkdvTanProfile α β y)) ξ -
      (c / β) * (-genMkdvTanProfile α β ξ) +
      (α / (3 * β)) * (-genMkdvTanProfile α β ξ) ^ 3 = 0 := by
  intro c
  rw [deriv_deriv_neg_eq]
  have h := genMkdvTanProfile_satisfies_duffingODE hαβ hcos
  dsimp only at h
  linarith

/-! ### NLS `sn`, complex `tanh`/`tan`, and real defocusing dark solitons (Eqs. 33–36) -/

/-- Characteristic parameter `μ_+ = c^2 + 4 η + √((c^2 + 4 η)^2 - 32 λ)` (Eq. 34). -/
noncomputable def muPlus (lam c η : ℝ) : ℝ :=
  c ^ 2 + 4 * η + √((c ^ 2 + 4 * η) ^ 2 - 32 * lam)

/-- Unfolding identity for `muPlus`. -/
theorem muPlus_def (lam c η : ℝ) :
    muPlus lam c η = c ^ 2 + 4 * η + √((c ^ 2 + 4 * η) ^ 2 - 32 * lam) :=
  (rfl)

/-- Characteristic parameter `μ_- = c^2 + 4 η - √((c^2 + 4 η)^2 - 32 λ)` (Eq. 34). -/
noncomputable def muMinus (lam c η : ℝ) : ℝ :=
  c ^ 2 + 4 * η - √((c ^ 2 + 4 * η) ^ 2 - 32 * lam)

/-- Unfolding identity for `muMinus`. -/
theorem muMinus_def (lam c η : ℝ) :
    muMinus lam c η = c ^ 2 + 4 * η - √((c ^ 2 + 4 * η) ^ 2 - 32 * lam) :=
  (rfl)

/-- Elliptic modulus parameter `m_n = μ_+ / μ_-` for the NLS travelling wave (Eq. 34). -/
noncomputable def nlsSnModulusParam (lam c η : ℝ) : ℝ :=
  muPlus lam c η / muMinus lam c η

/-- Unfolding identity for `nlsSnModulusParam`. -/
theorem nlsSnModulusParam_def (lam c η : ℝ) :
    nlsSnModulusParam lam c η = muPlus lam c η / muMinus lam c η :=
  (rfl)

/-- First critical frequency `η₁ = -(c^2 + 4 √(2 λ)) / 4` (paper's `β₁` in Eq. 35). -/
noncomputable def nlsCriticalEta₁ (lam c : ℝ) : ℝ :=
  -(c ^ 2 + 4 * √(2 * lam)) / 4

/-- Unfolding identity for `nlsCriticalEta₁`. -/
theorem nlsCriticalEta₁_def (lam c : ℝ) :
    nlsCriticalEta₁ lam c = -(c ^ 2 + 4 * √(2 * lam)) / 4 :=
  (rfl)

/-- Second critical frequency `η₂ = -(c^2 - 4 √(2 λ)) / 4` (paper's `β₂` in Eq. 35). -/
noncomputable def nlsCriticalEta₂ (lam c : ℝ) : ℝ :=
  -(c ^ 2 - 4 * √(2 * lam)) / 4

/-- Unfolding identity for `nlsCriticalEta₂`. -/
theorem nlsCriticalEta₂_def (lam c : ℝ) :
    nlsCriticalEta₂ lam c = -(c ^ 2 - 4 * √(2 * lam)) / 4 :=
  (rfl)

/-- Shift identity `η₁ + c^2 / 4 = -√(2 λ)`. -/
theorem nlsCriticalEta₁_add (lam c : ℝ) :
    nlsCriticalEta₁ lam c + c ^ 2 / 4 = -√(2 * lam) := by
  dsimp [nlsCriticalEta₁]
  ring

/-- Shift identity `η₂ + c^2 / 4 = √(2 λ)`. -/
theorem nlsCriticalEta₂_add (lam c : ℝ) :
    nlsCriticalEta₂ lam c + c ^ 2 / 4 = √(2 * lam) := by
  dsimp [nlsCriticalEta₂]
  ring

/-- Modulus-one characterization for `nlsSnModulusParam`: when `c^2 + 4 η ≠ 0` and
`0 ≤ (c^2 + 4 η)^2 - 32 λ`, `m_n = 1 ↔ (c^2 + 4 η)^2 = 32 λ` (Eq. 35). -/
theorem nlsSnModulusParam_eq_one_iff {lam c η : ℝ} (hcη : c ^ 2 + 4 * η ≠ 0)
    (hdisc : 0 ≤ (c ^ 2 + 4 * η) ^ 2 - 32 * lam) :
    nlsSnModulusParam lam c η = 1 ↔ (c ^ 2 + 4 * η) ^ 2 = 32 * lam := by
  rw [nlsSnModulusParam_def]
  by_cases hdm : muMinus lam c η = 0
  · have hsqrt : √((c ^ 2 + 4 * η) ^ 2 - 32 * lam) = c ^ 2 + 4 * η := by
      dsimp [muMinus] at hdm; linarith
    have hdisj : (c ^ 2 + 4 * η) ^ 2 - 32 * lam = (c ^ 2 + 4 * η) ^ 2 :=
      calc (c ^ 2 + 4 * η) ^ 2 - 32 * lam
          = √((c ^ 2 + 4 * η) ^ 2 - 32 * lam) ^ 2 := (Real.sq_sqrt hdisc).symm
        _ = (c ^ 2 + 4 * η) ^ 2 := by rw [hsqrt]
    rw [hdm, div_zero]
    constructor
    · intro h; norm_num at h
    · intro h
      have h0 : (c ^ 2 + 4 * η) ^ 2 = 0 := by linarith
      exact absurd h0 (pow_ne_zero 2 hcη)
  · rw [div_eq_one_iff_eq hdm]
    constructor
    · intro h
      have hsq0 : √((c ^ 2 + 4 * η) ^ 2 - 32 * lam) = 0 := by
        dsimp [muPlus, muMinus] at h; linarith
      have hsub : (c ^ 2 + 4 * η) ^ 2 - 32 * lam = 0 := by
        rw [← Real.sq_sqrt hdisc, hsq0, sq, mul_zero]
      linarith
    · intro h
      dsimp [muPlus, muMinus]
      rw [h, sub_self, Real.sqrt_zero, add_zero, sub_zero]

/-- Complex kink profile `ν₁(ξ) = i (2 / λ)^(1/4) tanh((λ / 2)^(1/4) ξ)` (Eq. 36a). -/
noncomputable def nlsComplexKinkProfile (lam : ℝ) (ξ : ℝ) : ℂ :=
  Complex.I * ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
    Complex.tanh (((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ))

/-- Unfolding identity for `nlsComplexKinkProfile`. -/
theorem nlsComplexKinkProfile_def (lam : ℝ) (ξ : ℝ) :
    nlsComplexKinkProfile lam ξ =
      Complex.I * ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
        Complex.tanh (((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ)) :=
  (rfl)

/-- Complex singular tangent profile `ν₂(ξ) = (2 / λ)^(1/4) tanh(i (λ / 2)^(1/4) ξ)` (Eq. 36b). -/
noncomputable def nlsComplexTanProfile (lam : ℝ) (ξ : ℝ) : ℂ :=
  ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
    Complex.tanh (Complex.I * ((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ))

/-- Unfolding identity for `nlsComplexTanProfile`. -/
theorem nlsComplexTanProfile_def (lam : ℝ) (ξ : ℝ) :
    nlsComplexTanProfile lam ξ =
      ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
        Complex.tanh (Complex.I * ((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ)) :=
  (rfl)

private lemma complex_tanh_ofReal (x : ℝ) : Complex.tanh (x : ℂ) = (Real.tanh x : ℂ) := by
  rw [Complex.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  push_cast [Complex.ofReal_sinh, Complex.ofReal_cosh]
  rfl

private lemma complex_tan_ofReal (x : ℝ) : Complex.tan (x : ℂ) = (Real.tan x : ℂ) := by
  rw [Complex.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  push_cast [Complex.ofReal_sin, Complex.ofReal_cos]
  rfl

private lemma nls_complex_rpow_eq {x : ℝ} (hx : 0 ≤ x) :
    ((x : ℂ) ^ (1 / 4 : ℂ)) = ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  have h := Complex.ofReal_cpow hx (1 / 4 : ℝ)
  push_cast at h
  exact h.symm

/-- Rewriting `nlsComplexTanProfile lam ξ` as `i (2 / λ)^(1/4) tan((λ / 2)^(1/4) ξ)`. -/
theorem nlsComplexTanProfile_eq_I_mul_tan {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    nlsComplexTanProfile lam ξ =
      Complex.I * ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
        Complex.tan (((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ)) := by
  rw [nlsComplexTanProfile_def, nls_complex_rpow_eq (by positivity : (0 : ℝ) ≤ lam / 2)]
  have harg : Complex.I * (((lam / 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (ξ : ℂ) =
      ((((lam / 2) ^ (1 / 4 : ℝ) * ξ : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  have harg2 : (((lam / 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (ξ : ℂ) =
      (((lam / 2) ^ (1 / 4 : ℝ) * ξ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, harg2, Complex.tanh_mul_I]
  ring

/-- Specialization of `nlsComplexKinkProfile` at `λ = 2`: `i tanh(ξ)`. -/
@[simp]
theorem nlsComplexKinkProfile_two (ξ : ℝ) :
    nlsComplexKinkProfile 2 ξ = Complex.I * Complex.tanh (ξ : ℂ) := by
  simp [nlsComplexKinkProfile_def]

/-- Specialization of `nlsComplexTanProfile` at `λ = 2`: `i tan(ξ)`. -/
@[simp]
theorem nlsComplexTanProfile_two (ξ : ℝ) :
    nlsComplexTanProfile 2 ξ = Complex.I * Complex.tan (ξ : ℂ) := by
  rw [nlsComplexTanProfile_eq_I_mul_tan (by norm_num)]
  simp

/-- Global real-smoothness of `nlsComplexKinkProfile lam` for `λ > 0`. -/
theorem contDiff_nlsComplexKinkProfile {lam : ℝ} (hlam : 0 < lam) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nlsComplexKinkProfile lam) := by
  have hfn : nlsComplexKinkProfile lam =
      fun ξ ↦ Complex.I * (((2 / lam) ^ (1 / 4 : ℝ) *
        Real.tanh ((lam / 2) ^ (1 / 4 : ℝ) * ξ) : ℝ) : ℂ) := by
    ext ξ
    rw [nlsComplexKinkProfile_def, nls_complex_rpow_eq (by positivity),
      nls_complex_rpow_eq (by positivity),
      show (((lam / 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (ξ : ℂ) =
        ((((lam / 2) ^ (1 / 4 : ℝ) * ξ : ℝ) : ℂ)) by push_cast; ring,
      complex_tanh_ofReal]
    push_cast; ring
  rw [hfn]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))))

private lemma deriv_ofReal_mul_I (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (ξ : ℝ) :
    deriv (deriv (fun y ↦ Complex.I * (f y : ℂ))) ξ =
      Complex.I * ((deriv (deriv f) ξ : ℝ) : ℂ) := by
  have hf0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (hf.of_le (by norm_num))
  have hf1d : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
  have hd1 : deriv (fun y ↦ Complex.I * (f y : ℂ)) =
      fun y ↦ Complex.I * ((deriv f y : ℝ) : ℂ) := funext fun y ↦
    (((hf0.differentiableAt (x := y)).hasDerivAt.ofReal_comp).const_mul Complex.I).deriv
  rw [hd1]
  exact (((hf1d.differentiableAt (x := ξ)).hasDerivAt.ofReal_comp).const_mul Complex.I).deriv

private lemma complex_I_mul_ode_zero {d2 v s lam : ℝ} (h : d2 + s * v - lam * v ^ 3 = 0) :
    Complex.I * (d2 : ℂ) - ((-s : ℝ) : ℂ) * (Complex.I * (v : ℂ)) +
      (lam : ℂ) * (Complex.I * (v : ℂ)) ^ 3 = 0 := by
  have hC : ((d2 + s * v - lam * v ^ 3 : ℝ) : ℂ) = 0 := by rw [h, Complex.ofReal_zero]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  push_cast at hC ⊢
  calc
    Complex.I * (d2 : ℂ) - (-((s : ℝ) : ℂ)) * (Complex.I * (v : ℂ)) +
        (lam : ℂ) * (Complex.I * (v : ℂ)) ^ 3
      = Complex.I * ((d2 : ℂ) + (s : ℂ) * (v : ℂ) - (lam : ℂ) * (v : ℂ) ^ 3) +
          (Complex.I ^ 3 + Complex.I) * ((lam : ℂ) * (v : ℂ) ^ 3) := by ring
    _ = 0 := by rw [hC, hI3]; ring

/-- For `λ > 0`, `ν₁(ξ) = i (2 / λ)^(1/4) tanh((λ / 2)^(1/4) ξ)` (Eq. 36a) solves the complex
polynomial ODE `ν'' - (η₁ + c^2 / 4) ν + λ ν^3 = 0` (Eq. 32 with `ν^3`). -/
theorem nlsComplexKinkProfile_satisfies_polyODE {lam : ℝ} (hlam : 0 < lam) (c ξ : ℝ) :
    deriv (deriv (nlsComplexKinkProfile lam)) ξ -
      ((nlsCriticalEta₁ lam c + c ^ 2 / 4 : ℝ) : ℂ) * nlsComplexKinkProfile lam ξ +
      (lam : ℂ) * nlsComplexKinkProfile lam ξ ^ 3 = 0 := by
  set r := lam / 2
  have hr : 0 < r := by positivity
  set f : ℝ → ℝ := fun y ↦ r⁻¹ ^ (1 / 4 : ℝ) * Real.tanh (r ^ (1 / 4 : ℝ) * y)
  have hfn : nlsComplexKinkProfile lam = fun y ↦ Complex.I * (f y : ℂ) := by
    ext y
    rw [nlsComplexKinkProfile_def, show 2 / lam = r⁻¹ by dsimp [r]; ring,
      nls_complex_rpow_eq (by positivity), nls_complex_rpow_eq (by positivity),
      show ((r ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (y : ℂ) = ((r ^ (1 / 4 : ℝ) * y : ℝ) : ℂ) by
        push_cast; ring, complex_tanh_ofReal]
    dsimp [f]; push_cast; ring
  have hf_cont : ContDiff ℝ 2 f :=
    contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))
  have hf_ode : deriv (deriv f) ξ + √(2 * lam) * f ξ - lam * f ξ ^ 3 = 0 := by
    have hd2 := scaled_tanh_second_deriv hr ξ
    change deriv (deriv f) ξ = -2 * √r * f ξ + 2 * r * f ξ ^ 3 at hd2
    have hsqrt_rel : √(2 * lam) = 2 * √r := by
      rw [show 2 * lam = 4 * r by dsimp [r]; ring, Real.sqrt_mul (by norm_num), sqrt_four]
    rw [hd2, hsqrt_rel, show lam = 2 * r by dsimp [r]; ring]; ring
  rw [hfn, deriv_ofReal_mul_I f hf_cont ξ, nlsCriticalEta₁_add]
  exact complex_I_mul_ode_zero hf_ode

/-- For `λ > 0`, away from poles `cos((λ / 2)^(1/4) ξ) = 0`,
`ν₂(ξ) = (2 / λ)^(1/4) tanh(i (λ / 2)^(1/4) ξ)` (Eq. 36b) solves the complex polynomial ODE
`ν'' - (η₂ + c^2 / 4) ν + λ ν^3 = 0`. -/
theorem nlsComplexTanProfile_satisfies_polyODE {lam : ℝ} (hlam : 0 < lam) (c : ℝ) {ξ : ℝ}
    (hcos : Real.cos ((lam / 2) ^ (1 / 4 : ℝ) * ξ) ≠ 0) :
    deriv (deriv (nlsComplexTanProfile lam)) ξ -
      ((nlsCriticalEta₂ lam c + c ^ 2 / 4 : ℝ) : ℂ) * nlsComplexTanProfile lam ξ +
      (lam : ℂ) * nlsComplexTanProfile lam ξ ^ 3 = 0 := by
  set r := lam / 2
  have hr : 0 < r := by positivity
  set A := r⁻¹ ^ (1 / 4 : ℝ)
  set κ := r ^ (1 / 4 : ℝ)
  set g : ℝ → ℝ := fun y ↦ A * Real.tan (κ * y)
  have hfn : nlsComplexTanProfile lam = fun y ↦ Complex.I * (g y : ℂ) := by
    ext y
    rw [nlsComplexTanProfile_eq_I_mul_tan hlam, show 2 / lam = r⁻¹ by dsimp [r]; ring,
      nls_complex_rpow_eq (by positivity), nls_complex_rpow_eq (by positivity),
      show ((κ : ℝ) : ℂ) * (y : ℂ) = ((κ * y : ℝ) : ℂ) by push_cast; ring, complex_tan_ofReal]
    dsimp [g]; push_cast; ring
  have hcont : Continuous fun y : ℝ ↦ Real.cos (κ * y) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hderiv_ev :
      deriv (fun y ↦ Complex.I * (g y : ℂ)) =ᶠ[nhds ξ]
        fun y ↦ Complex.I * ((deriv g y : ℝ) : ℂ) := by
    filter_upwards [hcont.continuousAt.eventually_ne hcos] with y hy
    have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ y := by
      simpa using (hasDerivAt_id y).const_mul κ
    have hgd : HasDerivAt g (A * (1 / Real.cos (κ * y) ^ 2 * κ)) y :=
      ((Real.hasDerivAt_tan hy).comp y hlin).const_mul A
    have hdC : HasDerivAt (fun z ↦ Complex.I * (g z : ℂ))
        (Complex.I * ((A * (1 / Real.cos (κ * y) ^ 2 * κ) : ℝ) : ℂ)) y :=
      (hgd.ofReal_comp).const_mul Complex.I
    rw [hdC.deriv, hgd.deriv]
  have hd1_g_ev : deriv g =ᶠ[nhds ξ] fun y ↦ A * κ * (1 + Real.tan (κ * y) ^ 2) :=
    scaled_tan_deriv_eventuallyEq hcos
  have hgd1_at :
      HasDerivAt (fun y ↦ A * κ * (1 + Real.tan (κ * y) ^ 2)) (deriv (deriv g) ξ) ξ := by
    have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ ξ := by
      simpa using (hasDerivAt_id ξ).const_mul κ
    have ht : HasDerivAt (fun y ↦ Real.tan (κ * y)) (κ * (1 + Real.tan (κ * ξ) ^ 2)) ξ :=
      ((hasDerivAt_tan_sq hcos).comp ξ hlin).congr_deriv (by ring)
    have hd : HasDerivAt (fun y ↦ A * κ * (1 + Real.tan (κ * y) ^ 2))
        (A * κ * (2 * Real.tan (κ * ξ) * (κ * (1 + Real.tan (κ * ξ) ^ 2)))) ξ :=
      (((ht.fun_pow 2).const_add 1).const_mul (A * κ)).congr_deriv (by ring)
    rwa [hd1_g_ev.deriv_eq, hd.deriv]
  have hd2_g_ev :
      (fun y ↦ Complex.I * ((deriv g y : ℝ) : ℂ)) =ᶠ[nhds ξ]
        fun y ↦ Complex.I * ((A * κ * (1 + Real.tan (κ * y) ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hd1_g_ev] with y hy; rw [hy]
  have hd2_C : deriv (deriv (nlsComplexTanProfile lam)) ξ =
      Complex.I * ((deriv (deriv g) ξ : ℝ) : ℂ) := by
    rw [hfn, hderiv_ev.deriv_eq, hd2_g_ev.deriv_eq]
    exact ((hgd1_at.ofReal_comp).const_mul Complex.I).deriv
  have hg_ode : deriv (deriv g) ξ + (-√(2 * lam)) * g ξ - lam * g ξ ^ 3 = 0 := by
    have hd2 := scaled_tan_second_deriv hr hcos
    change deriv (deriv g) ξ = 2 * √r * g ξ + 2 * r * g ξ ^ 3 at hd2
    have hsqrt_rel : √(2 * lam) = 2 * √r := by
      rw [show 2 * lam = 4 * r by dsimp [r]; ring, Real.sqrt_mul (by norm_num), sqrt_four]
    rw [hd2, hsqrt_rel, show lam = 2 * r by dsimp [r]; ring]; ring
  rw [hd2_C, hfn, nlsCriticalEta₂_add]
  simpa using complex_I_mul_ode_zero hg_ode

/-- Real dark kink soliton profile `(2 / κ)^(1/4) tanh((κ / 2)^(1/4) ξ)` for the defocusing
cubic NLS equation (`λ = -κ < 0`). -/
noncomputable def nlsDarkKinkProfile (κ ξ : ℝ) : ℝ :=
  (2 / κ) ^ (1 / 4 : ℝ) * Real.tanh ((κ / 2) ^ (1 / 4 : ℝ) * ξ)

/-- Unfolding identity for `nlsDarkKinkProfile`. -/
theorem nlsDarkKinkProfile_def (κ ξ : ℝ) :
    nlsDarkKinkProfile κ ξ = (2 / κ) ^ (1 / 4 : ℝ) * Real.tanh ((κ / 2) ^ (1 / 4 : ℝ) * ξ) :=
  (rfl)

/-- Global smoothness of `nlsDarkKinkProfile κ` for every `κ : ℝ`. -/
theorem contDiff_nlsDarkKinkProfile (κ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nlsDarkKinkProfile κ) := by
  rw [show nlsDarkKinkProfile κ =
      fun ξ ↦ (2 / κ) ^ (1 / 4 : ℝ) * Real.tanh ((κ / 2) ^ (1 / 4 : ℝ) * ξ) from
    funext (nlsDarkKinkProfile_def κ)]
  exact contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))

/-- For defocusing NLS (`λ < 0`, `κ = -λ > 0`), `nlsDarkKinkProfile (-λ)` solves the real Duffing
ODE `ν'' - (η + c^2 / 4) ν + λ ν^3 = 0` at `η = -(c^2 + 4 √(2 κ)) / 4`. -/
theorem nlsDarkKinkProfile_satisfies_duffingODE {lam : ℝ} (hlam : lam < 0) (c ξ : ℝ) :
    let η := -(c ^ 2 + 4 * √(2 * (-lam))) / 4
    deriv (deriv (nlsDarkKinkProfile (-lam))) ξ -
      (η + c ^ 2 / 4) * nlsDarkKinkProfile (-lam) ξ +
      lam * nlsDarkKinkProfile (-lam) ξ ^ 3 = 0 := by
  intro η
  set r := (-lam) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hfn : nlsDarkKinkProfile (-lam) =
      fun y ↦ r⁻¹ ^ (1 / 4 : ℝ) * Real.tanh (r ^ (1 / 4 : ℝ) * y) :=
    funext fun y ↦ by rw [nlsDarkKinkProfile_def, show 2 / (-lam) = r⁻¹ by dsimp [r]; ring]
  rw [hfn, scaled_tanh_second_deriv hr]
  have hη_eq : η + c ^ 2 / 4 = -2 * √r := by
    dsimp [η]
    rw [show 2 * (-lam) = 4 * r by dsimp [r]; ring, Real.sqrt_mul (by norm_num), sqrt_four]
    ring
  rw [hη_eq, show lam = -2 * r by dsimp [r]; ring]
  ring

/-- The modulated dark kink soliton solves the defocusing cubic NLS equation (Eq. 6) for `λ < 0`
at `η = -(c^2 + 4 √(2 (-λ))) / 4`. -/
theorem nlsDarkKink_isNLSSolution {lam : ℝ} (hlam : lam < 0) (c : ℝ) :
    let η := -(c ^ 2 + 4 * √(2 * (-lam))) / 4
    IsNLSSolution lam (nlsModulatedTravellingWave c η (nlsDarkKinkProfile (-lam))) :=
  isNLSSolution_modulatedTravellingWave_of_duffingODE
    (contDiff_nlsDarkKinkProfile (-lam)) lam c _ (nlsDarkKinkProfile_satisfies_duffingODE hlam c)

/-- For defocusing cubic NLS (`λ < 0`), whenever `η + c^2 / 4 < -√(2 (-λ))`, the real elliptic
`genMkdvSnProfile (η + c^2 / 4) λ` yields a modulated travelling-wave solution of
`IsNLSSolution λ` (Eq. 6). -/
theorem nlsSnSoliton_isNLSSolution_of_neg {lam c η : ℝ} (hlam : lam < 0)
    (hη : η + c ^ 2 / 4 < -√(2 * (-lam))) :
    IsNLSSolution lam
      (nlsModulatedTravellingWave c η (genMkdvSnProfile (η + c ^ 2 / 4) lam)) := by
  set a := η + c ^ 2 / 4
  have hsqrt_pos : 0 < √(2 * (-lam)) := Real.sqrt_pos.mpr (by linarith)
  have ha : a < 0 := lt_trans hη (neg_lt_zero.mpr hsqrt_pos)
  have ha_sq : 2 * (-lam) < a ^ 2 := by
    have hpos : √(2 * (-lam)) < -a := by linarith
    calc
      2 * (-lam) = √(2 * (-lam)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ < (-a) ^ 2 := sq_lt_sq' (by linarith) hpos
      _ = a ^ 2 := neg_sq a
  exact isNLSSolution_modulatedTravellingWave_of_duffingODE (contDiff_genMkdvSnProfile a lam)
    lam c η (genMkdvSnProfile_satisfies_duffingODE_of_nonpos ha (by linarith) hlam.le)

/-- For focusing cubic NLS (`0 < λ`), the real imaginary-modulus `sd` branch of
`genMkdvSnProfile (η + c^2 / 4) λ` yields a modulated travelling-wave solution of
`IsNLSSolution λ` (Eq. 6) for every `c η : ℝ`. -/
theorem nlsSnSoliton_isNLSSolution_of_pos {lam : ℝ} (hlam : 0 < lam) (c η : ℝ) :
    IsNLSSolution lam
      (nlsModulatedTravellingWave c η (genMkdvSnProfile (η + c ^ 2 / 4) lam)) :=
  isNLSSolution_modulatedTravellingWave_of_duffingODE
    (contDiff_genMkdvSnProfile (η + c ^ 2 / 4) lam) lam c η
    (genMkdvSnProfile_satisfies_duffingODE_of_pos (η + c ^ 2 / 4) hlam)

end Papers.arxiv_2508_18994
