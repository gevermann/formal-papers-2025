module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_04197.MaxwellianMoments

/-!
# Parametric Gaussian Differentiation Under the Integral Sign

Closed 1D Gaussian-monomial Leibniz differentiation-under-the-integral engine on
`EuclideanSpace ℝ (Fin 2)`, together with smooth compressible shear-flow profiles and shared
Gaussian/calculus reduction lemmas for `arXiv:2510.04197v2`.

## Main definitions

- `gaussTerm`: parametric 2D Gaussian-monomial term
  `a s * v₀^p * v₁^q * exp(-((v₀-b s)²+v₁²)/(2 T s))`.
- `gaussTermDeriv`: exact 6-term `gaussTerm` expansion of `∂_s (gaussTerm a b T p q s v)`.
- `shearContRho`, `shearContU`, `shearContT`, `shearF0`, `shearG0`: smooth compressible
  Couette/shear-flow profile and equilibrium distributions.

## Main results

- `integrable_gaussTerm`, `hasDerivAt_gaussTerm`, `hasDerivAt_integral_gaussTerm`,
  `hasDerivAt_integral_gaussTerm_on_ball`, `hasDerivAt_integral_sum_gaussTerm`: dominated
  Leibniz differentiation under the integral sign.
- `fEq_eq_gaussTerm`, `energyIntegrand_shearCont_eq`, `mul_gaussTermDeriv`,
  `fderiv_eq_of_depends_on_coord1`, `dxCoord_zero_of_depends_on_coord1`: shared reduction lemmas.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Gaussian-monomial Leibniz engine on `EuclideanSpace ℝ (Fin 2)` -/

/-- Parametric 2D Gaussian-monomial term
`a(s) * (v 0)^p * (v 1)^q * exp (-((v 0 - b(s))^2 + (v 1)^2) / (2 * T(s)))`. -/
def gaussTerm (a b T : ℝ → ℝ) (p q : ℕ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a s * (v 0) ^ p * (v 1) ^ q *
    Real.exp (-((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s))

/-- Unapplied definitional equation for `gaussTerm`. -/
theorem gaussTerm_def (a b T : ℝ → ℝ) (p q : ℕ) :
    gaussTerm a b T p q = fun s v ↦ a s * (v 0) ^ p * (v 1) ^ q *
      Real.exp (-((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s)) :=
  funext fun s ↦ funext fun v ↦ gaussTerm.eq_1 a b T p q s v

/-- Pointwise evaluation equation for `gaussTerm`. -/
@[simp, grind =]
theorem gaussTerm_apply (a b T : ℝ → ℝ) (p q : ℕ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    gaussTerm a b T p q s v = a s * (v 0) ^ p * (v 1) ^ q *
      Real.exp (-((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s)) :=
  gaussTerm.eq_1 a b T p q s v

/-- Exact `s`-derivative of `gaussTerm a b T p q` expressed as a 6-term `gaussTerm` sum. -/
def gaussTermDeriv (a b T a' b' T' : ℝ → ℝ) (p q : ℕ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gaussTerm a' b T p q s v +
  gaussTerm (fun r ↦ a r * (-(b r * b' r / T r) + b r ^ 2 * T' r / (2 * T r ^ 2)))
    b T p q s v +
  gaussTerm (fun r ↦ a r * b' r / T r) b T (p + 1) q s v +
  gaussTerm (fun r ↦ -(a r * b r * T' r / T r ^ 2)) b T (p + 1) q s v +
  gaussTerm (fun r ↦ a r * T' r / (2 * T r ^ 2)) b T (p + 2) q s v +
  gaussTerm (fun r ↦ a r * T' r / (2 * T r ^ 2)) b T p (q + 2) s v

/-- Unapplied definitional equation for `gaussTermDeriv`. -/
theorem gaussTermDeriv_def (a b T a' b' T' : ℝ → ℝ) (p q : ℕ) :
    gaussTermDeriv a b T a' b' T' p q = fun s v ↦
      gaussTerm a' b T p q s v +
      gaussTerm (fun r ↦ a r * (-(b r * b' r / T r) + b r ^ 2 * T' r / (2 * T r ^ 2)))
        b T p q s v +
      gaussTerm (fun r ↦ a r * b' r / T r) b T (p + 1) q s v +
      gaussTerm (fun r ↦ -(a r * b r * T' r / T r ^ 2)) b T (p + 1) q s v +
      gaussTerm (fun r ↦ a r * T' r / (2 * T r ^ 2)) b T (p + 2) q s v +
      gaussTerm (fun r ↦ a r * T' r / (2 * T r ^ 2)) b T p (q + 2) s v :=
  funext fun s ↦ funext fun v ↦ gaussTermDeriv.eq_1 a b T a' b' T' p q s v

/-- Pointwise evaluation equation for `gaussTermDeriv`. -/
@[simp, grind =]
theorem gaussTermDeriv_apply (a b T a' b' T' : ℝ → ℝ) (p q : ℕ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    gaussTermDeriv a b T a' b' T' p q s v =
      gaussTerm a' b T p q s v +
      gaussTerm (fun r ↦ a r * (-(b r * b' r / T r) + b r ^ 2 * T' r / (2 * T r ^ 2)))
        b T p q s v +
      gaussTerm (fun r ↦ a r * b' r / T r) b T (p + 1) q s v +
      gaussTerm (fun r ↦ -(a r * b r * T' r / T r ^ 2)) b T (p + 1) q s v +
      gaussTerm (fun r ↦ a r * T' r / (2 * T r ^ 2)) b T (p + 2) q s v +
      gaussTerm (fun r ↦ a r * T' r / (2 * T r ^ 2)) b T p (q + 2) s v :=
  gaussTermDeriv.eq_1 a b T a' b' T' p q s v

/-- Pointwise parameter differentiation of `gaussTerm a b T p q · v`. -/
theorem hasDerivAt_gaussTerm {a b T a' b' T' : ℝ → ℝ} (p q : ℕ) {s : ℝ}
    (hT : T s ≠ 0) (ha : HasDerivAt a (a' s) s) (hb : HasDerivAt b (b' s) s)
    (hTd : HasDerivAt T (T' s) s) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun r ↦ gaussTerm a b T p q r v)
      (gaussTermDeriv a b T a' b' T' p q s v) s := by
  have hsub : HasDerivAt (fun r ↦ v 0 - b r) (-b' s) s := hb.const_sub (v 0)
  have hnum : HasDerivAt (fun r ↦ -((v 0 - b r) ^ 2 + (v 1) ^ 2))
      (-(2 * (v 0 - b s) ^ (2 - 1) * (-b' s))) s :=
    ((hsub.pow 2).add_const ((v 1) ^ 2)).neg
  have harg : HasDerivAt (fun r ↦ -((v 0 - b r) ^ 2 + (v 1) ^ 2) / (2 * T r))
      ((-(2 * (v 0 - b s) ^ (2 - 1) * (-b' s)) * (2 * T s) -
        (-((v 0 - b s) ^ 2 + (v 1) ^ 2)) * (2 * T' s)) / (2 * T s) ^ 2) s :=
    hnum.div (hTd.const_mul 2) (mul_ne_zero two_ne_zero hT)
  have hfull := (ha.mul_const ((v 0) ^ p * (v 1) ^ q)).mul harg.exp
  have heq : (fun r ↦ gaussTerm a b T p q r v) =
      fun r ↦ a r * ((v 0) ^ p * (v 1) ^ q) *
        Real.exp (-((v 0 - b r) ^ 2 + (v 1) ^ 2) / (2 * T r)) := by
    ext r; rw [gaussTerm_apply]; ring
  rw [heq]; refine hfull.congr_deriv ?_
  rw [gaussTermDeriv_apply]
  simp only [gaussTerm_apply, Nat.add_one_sub_one, pow_add, pow_one]
  generalize Real.exp (-((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s)) = E
  field_simp [hT]; ring

private lemma continuous_coord (i : Fin 2) :
    Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v i :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous

private lemma continuous_gaussTerm (a b T : ℝ → ℝ) (p q : ℕ) (s : ℝ) :
    Continuous (gaussTerm a b T p q s) := by
  rw [show gaussTerm a b T p q s = fun v ↦ a s * (v 0) ^ p * (v 1) ^ q *
      Real.exp (-((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s)) from
    funext (gaussTerm_apply a b T p q s)]
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  exact ((continuous_const.mul (h0.pow p)).mul (h1.pow q)).mul (Real.continuous_exp.comp
    (((((h0.sub continuous_const).pow 2).add (h1.pow 2)).neg).div_const (2 * T s)))

private lemma abs_pow_mul_exp_le {c : ℝ} (hc : 0 < c) (k : ℕ) (x : ℝ) :
    |x| ^ k * Real.exp (-x ^ 2 / c) ≤ 1 + (Nat.factorial k : ℝ) * c ^ k := by
  have hpow : |x| ^ k ≤ 1 + x ^ (2 * k) := by
    rcases le_or_gt |x| 1 with hle | hgt
    · have h0 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
      linarith [pow_le_one₀ (abs_nonneg x) hle (n := k)]
    · have h1 : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hgt.le (by omega)
      rw [pow_mul, sq_abs, ← pow_mul] at h1; linarith
  have hexp_bound : x ^ (2 * k) * Real.exp (-x ^ 2 / c) ≤ (Nat.factorial k : ℝ) * c ^ k := by
    have hdiv := @Real.pow_div_factorial_le_exp (x ^ 2 / c) (div_nonneg (sq_nonneg x) hc.le) k
    rw [div_pow, ← pow_mul] at hdiv
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-x ^ 2 / c)).le
    have hcancel : Real.exp (x ^ 2 / c) * Real.exp (-x ^ 2 / c) = 1 := by
      rw [← Real.exp_add, show x ^ 2 / c + -x ^ 2 / c = 0 by ring, Real.exp_zero]
    rw [hcancel] at hmul
    have hpos : 0 < (Nat.factorial k : ℝ) * c ^ k :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hc k)
    have hle : x ^ (2 * k) * Real.exp (-x ^ 2 / c) / ((Nat.factorial k : ℝ) * c ^ k) ≤ 1 := by
      simpa only [div_div, mul_comm (c ^ k) (Nat.factorial k : ℝ), mul_div_right_comm] using hmul
    exact (div_le_one hpos).mp hle
  have hexp_le1 : Real.exp (-x ^ 2 / c) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hc.le)
  have h1 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-x ^ 2 / c)).le
  rw [add_mul, one_mul] at h1; linarith

private def gaussBound (C Tmax : ℝ) (p q : ℕ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C * (|v 0| ^ p * |v 1| ^ q * Real.exp (-((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax)))

private lemma integrable_gaussBound (C : ℝ) {Tmax : ℝ} (hT : 0 < Tmax) (p q : ℕ) :
    Integrable (gaussBound C Tmax p q) := by
  have hθ4 : 0 < 4 * Tmax := mul_pos (by norm_num) hT
  let M0 : ℝ := 1 + (Nat.factorial p : ℝ) * (8 * Tmax) ^ p
  let M1 : ℝ := 1 + (Nat.factorial q : ℝ) * (8 * Tmax) ^ q
  let K : ℝ := |C| * (M0 * M1 * (2 * Real.pi * (4 * Tmax)))
  have hmeas : AEStronglyMeasurable (gaussBound C Tmax p q) volume :=
    (continuous_const.mul ((((continuous_coord 0).abs.pow p).mul
      ((continuous_coord 1).abs.pow q)).mul (Real.continuous_exp.comp
      (((((continuous_coord 0).pow 2).add ((continuous_coord 1).pow 2)).neg).div_const
        (4 * Tmax))))).aestronglyMeasurable
  refine ((integrable_fEq 2 1 0 one_pos hθ4).const_mul K).mono' hmeas
    (Eventually.of_forall fun v ↦ ?_)
  have h0b := abs_pow_mul_exp_le (by positivity : 0 < 8 * Tmax) p (v 0)
  have h1b := abs_pow_mul_exp_le (by positivity : 0 < 8 * Tmax) q (v 1)
  have hexp_split : Real.exp (-((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax)) =
      Real.exp (-(v 0) ^ 2 / (8 * Tmax)) * Real.exp (-(v 1) ^ 2 / (8 * Tmax)) *
        Real.exp (-((v 0) ^ 2 + (v 1) ^ 2) / (8 * Tmax)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hf_eq' : Real.exp (-((v 0) ^ 2 + (v 1) ^ 2) / (8 * Tmax)) =
      (2 * Real.pi * (4 * Tmax)) * fEq 2 1 0 1 (4 * Tmax) v := by
    rw [fEq_apply, KineticTransport.maxwellian_apply, sub_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, one_mul]
    field_simp [Real.pi_ne_zero, hT.ne']; congr 2; ring
  have hf_nonneg : 0 ≤ fEq 2 1 0 1 (4 * Tmax) v := by
    rw [fEq_apply]; exact KineticTransport.maxwellian_nonneg 2 zero_le_one 0 (by positivity) v
  rw [Real.norm_eq_abs, gaussBound, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_abs,
    abs_abs, abs_of_pos (Real.exp_pos _), hexp_split, hf_eq']
  calc |C| * (|v 0| ^ p * |v 1| ^ q * (Real.exp (-(v 0) ^ 2 / (8 * Tmax)) *
          Real.exp (-(v 1) ^ 2 / (8 * Tmax)) *
          ((2 * Real.pi * (4 * Tmax)) * fEq 2 1 0 1 (4 * Tmax) v)))
      = |C| * ((|v 0| ^ p * Real.exp (-(v 0) ^ 2 / (8 * Tmax))) *
          (|v 1| ^ q * Real.exp (-(v 1) ^ 2 / (8 * Tmax))) *
          ((2 * Real.pi * (4 * Tmax)) * fEq 2 1 0 1 (4 * Tmax) v)) := by ring
    _ ≤ |C| * (M0 * M1 * ((2 * Real.pi * (4 * Tmax)) * fEq 2 1 0 1 (4 * Tmax) v)) := by gcongr
    _ = K * fEq 2 1 0 1 (4 * Tmax) v := by dsimp only [K]; ring

private lemma norm_gaussTerm_le_gaussBound {a b T : ℝ → ℝ} (p q : ℕ) {s Amax Bmax Tmin Tmax : ℝ}
    (hTmin : 0 < Tmin) (hT_lo : Tmin ≤ T s) (hT_hi : T s ≤ Tmax)
    (ha : |a s| ≤ Amax) (hb : |b s| ≤ Bmax) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖gaussTerm a b T p q s v‖ ≤
      gaussBound (Amax * Real.exp (Bmax ^ 2 / (2 * Tmin))) Tmax p q v := by
  have hTs : 0 < T s := lt_of_lt_of_le hTmin hT_lo
  have hTmax : 0 < Tmax := lt_of_lt_of_le hTs hT_hi
  have hA : 0 ≤ Amax := (abs_nonneg (a s)).trans ha
  have hb2 : (b s) ^ 2 ≤ Bmax ^ 2 := by have := abs_le.mp hb; nlinarith only [this]
  have hquad : ((v 0) ^ 2 + (v 1) ^ 2) / 2 - Bmax ^ 2 ≤ (v 0 - b s) ^ 2 + (v 1) ^ 2 := by
    nlinarith only [sq_nonneg (v 0 - 2 * b s), hb2]
  have h1 : -((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s) ≤
      Bmax ^ 2 / (2 * T s) - ((v 0) ^ 2 + (v 1) ^ 2) / (4 * T s) := by
    calc -((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s)
        ≤ -(((v 0) ^ 2 + (v 1) ^ 2) / 2 - Bmax ^ 2) / (2 * T s) :=
          div_le_div_of_nonneg_right (neg_le_neg hquad) (by positivity)
      _ = Bmax ^ 2 / (2 * T s) - ((v 0) ^ 2 + (v 1) ^ 2) / (4 * T s) := by ring
  have h2 : Bmax ^ 2 / (2 * T s) ≤ Bmax ^ 2 / (2 * Tmin) :=
    div_le_div_of_nonneg_left (sq_nonneg Bmax) (by positivity) (by linarith)
  have h3 : ((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax) ≤ ((v 0) ^ 2 + (v 1) ^ 2) / (4 * T s) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hexp : Real.exp (-((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s)) ≤
      Real.exp (Bmax ^ 2 / (2 * Tmin)) * Real.exp (-((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      rw [show -((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax) =
        -(((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax)) by ring]
      linarith)
  rw [gaussTerm_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos (Real.exp_pos _)]
  dsimp only [gaussBound]
  calc |a s| * |v 0| ^ p * |v 1| ^ q * Real.exp (-((v 0 - b s) ^ 2 + (v 1) ^ 2) / (2 * T s))
      ≤ Amax * |v 0| ^ p * |v 1| ^ q * (Real.exp (Bmax ^ 2 / (2 * Tmin)) *
            Real.exp (-((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax))) := by gcongr
    _ = Amax * Real.exp (Bmax ^ 2 / (2 * Tmin)) *
          (|v 0| ^ p * |v 1| ^ q * Real.exp (-((v 0) ^ 2 + (v 1) ^ 2) / (4 * Tmax))) := by ring

/-- Integrability of `gaussTerm a b T p q s` on `EuclideanSpace ℝ (Fin 2)` whenever `0 < T s`. -/
theorem integrable_gaussTerm {a b T : ℝ → ℝ} (p q : ℕ) {s : ℝ} (hT : 0 < T s) :
    Integrable (gaussTerm a b T p q s) := by
  refine (integrable_gaussBound (|a s| * Real.exp ((b s) ^ 2 / (2 * T s))) hT p q).mono'
    (continuous_gaussTerm a b T p q s).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  simpa only [sq_abs] using norm_gaussTerm_le_gaussBound p q hT le_rfl le_rfl le_rfl le_rfl v

private lemma norm_add6_le (x₁ x₂ x₃ x₄ x₅ x₆ : ℝ) :
    ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ := by
  simp only [Real.norm_eq_abs]
  linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
    abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]

/-- Differentiation under the integral sign for a single `gaussTerm` on `ball s₀ δ`
with uniform bounds. -/
theorem hasDerivAt_integral_gaussTerm {a b T a' b' T' : ℝ → ℝ} (p q : ℕ)
    {s₀ δ Tmin Tmax Bmax M : ℝ} (hδ : 0 < δ) (hTmin : 0 < Tmin)
    (hT_bd : ∀ s ∈ ball s₀ δ, Tmin ≤ T s ∧ T s ≤ Tmax)
    (hb_bd : ∀ s ∈ ball s₀ δ, |b s| ≤ Bmax)
    (hM : ∀ s ∈ ball s₀ δ, |a s| ≤ M ∧ |a' s| ≤ M ∧ |b' s| ≤ M ∧ |T' s| ≤ M)
    (ha : ∀ s ∈ ball s₀ δ, HasDerivAt a (a' s) s)
    (hb : ∀ s ∈ ball s₀ δ, HasDerivAt b (b' s) s)
    (hTd : ∀ s ∈ ball s₀ δ, HasDerivAt T (T' s) s) :
    Integrable (gaussTermDeriv a b T a' b' T' p q s₀) ∧
    HasDerivAt (fun s ↦ ∫ v, gaussTerm a b T p q s v)
      (∫ v, gaussTermDeriv a b T a' b' T' p q s₀ v) s₀ := by
  have hs0 : s₀ ∈ ball s₀ δ := mem_ball_self hδ
  have hT0 : 0 < T s₀ := lt_of_lt_of_le hTmin (hT_bd s₀ hs0).1
  have hTmax : 0 < Tmax := lt_of_lt_of_le hT0 (hT_bd s₀ hs0).2
  have hB : 0 ≤ Bmax := (abs_nonneg (b s₀)).trans (hb_bd s₀ hs0)
  have hM0 : 0 ≤ M := (abs_nonneg (a s₀)).trans (hM s₀ hs0).1
  set E : ℝ := Real.exp (Bmax ^ 2 / (2 * Tmin))
  set C0 : ℝ := (M + M * (Bmax * M / Tmin + Bmax ^ 2 * M / (2 * Tmin ^ 2))) * E
  set C1 : ℝ := (M * M / Tmin + M * Bmax * M / Tmin ^ 2) * E
  set C2 : ℝ := (M * M / (2 * Tmin ^ 2)) * E
  let c2 := fun r ↦ a r * (-(b r * b' r / T r) + b r ^ 2 * T' r / (2 * T r ^ 2))
  let c3 := fun r ↦ a r * b' r / T r
  let c4 := fun r ↦ -(a r * b r * T' r / T r ^ 2)
  let c5 := fun r ↦ a r * T' r / (2 * T r ^ 2)
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    gaussBound C0 Tmax p q v + gaussBound C1 Tmax (p + 1) q v +
      gaussBound C2 Tmax (p + 2) q v + gaussBound C2 Tmax p (q + 2) v
  have hbound_int : Integrable bound :=
    (((integrable_gaussBound C0 hTmax p q).add (integrable_gaussBound C1 hTmax (p + 1) q)).add
      (integrable_gaussBound C2 hTmax (p + 2) q)).add (integrable_gaussBound C2 hTmax p (q + 2))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (gaussTerm a b T p q s) volume :=
    eventually_of_mem (ball_mem_nhds s₀ hδ) fun s _ ↦
      (continuous_gaussTerm a b T p q s).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (gaussTermDeriv a b T a' b' T' p q s₀) volume := by
    rw [show gaussTermDeriv a b T a' b' T' p q s₀ = fun v ↦ gaussTerm a' b T p q s₀ v +
        gaussTerm c2 b T p q s₀ v + gaussTerm c3 b T (p + 1) q s₀ v +
        gaussTerm c4 b T (p + 1) q s₀ v + gaussTerm c5 b T (p + 2) q s₀ v +
        gaussTerm c5 b T p (q + 2) s₀ v from funext (gaussTermDeriv_apply a b T a' b' T' p q s₀)]
    have cg : ∀ {f : ℝ → ℝ} {a0 b0 : ℕ}, Continuous (gaussTerm f b T a0 b0 s₀) :=
      fun {f} {a0 b0} ↦ continuous_gaussTerm f b T a0 b0 s₀
    exact (((((cg.add cg).add cg).add cg).add cg).add cg).aestronglyMeasurable
  have h_bound : ∀ᵐ v, ∀ s ∈ ball s₀ δ, ‖gaussTermDeriv a b T a' b' T' p q s v‖ ≤ bound v := by
    refine Eventually.of_forall fun v s hs ↦ ?_
    obtain ⟨hTlo, hThi⟩ := hT_bd s hs
    have hTs : 0 < T s := lt_of_lt_of_le hTmin hTlo
    have hbs := hb_bd s hs; obtain ⟨has, ha's, hb's, hT's⟩ := hM s hs
    have hTlo2 : Tmin ^ 2 ≤ T s ^ 2 := pow_le_pow_left₀ hTmin.le hTlo 2
    have h2Tlo2 : 2 * Tmin ^ 2 ≤ 2 * T s ^ 2 := mul_le_mul_of_nonneg_left hTlo2 zero_le_two
    have hc2 : |c2 s| ≤ M * (Bmax * M / Tmin + Bmax ^ 2 * M / (2 * Tmin ^ 2)) := by
      dsimp only [c2]; rw [abs_mul]
      refine mul_le_mul has ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hM0
      · rw [abs_neg, abs_div, abs_mul, abs_of_pos hTs]
        exact div_le_div₀ (mul_nonneg hB hM0) (mul_le_mul hbs hb's (abs_nonneg _) hB) hTmin hTlo
      · rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2 * T s ^ 2)]
        have hb2' : |b s| ^ 2 * |T' s| ≤ Bmax ^ 2 * M :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbs 2)
            (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hT's (sq_nonneg Bmax))
        exact div_le_div₀ (mul_nonneg (sq_nonneg Bmax) hM0) hb2' (by positivity) h2Tlo2
    have hc3 : |c3 s| ≤ M * M / Tmin := by
      dsimp only [c3]; rw [abs_div, abs_mul, abs_of_pos hTs]
      exact div_le_div₀ (mul_nonneg hM0 hM0) (mul_le_mul has hb's (abs_nonneg _) hM0) hTmin hTlo
    have hc4 : |c4 s| ≤ M * Bmax * M / Tmin ^ 2 := by
      dsimp only [c4]; rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hTs)]
      exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul has hbs (abs_nonneg _) hM0) hT's
        (abs_nonneg _) (mul_nonneg hM0 hB)) (sq_pos_of_pos hTmin) hTlo2
    have hc5 : |c5 s| ≤ M * M / (2 * Tmin ^ 2) := by
      dsimp only [c5]; rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * T s ^ 2)]
      exact div_le_div₀ (by positivity) (mul_le_mul has hT's (abs_nonneg _) hM0)
        (by positivity) h2Tlo2
    have nb : ∀ (a0 b0 : ℕ) {f : ℝ → ℝ} {A : ℝ}, |f s| ≤ A →
        ‖gaussTerm f b T a0 b0 s v‖ ≤
          gaussBound (A * Real.exp (Bmax ^ 2 / (2 * Tmin))) Tmax a0 b0 v :=
      fun a0 b0 {f} {A} hf ↦
        norm_gaussTerm_le_gaussBound (a := f) (b := b) (T := T) a0 b0 hTmin hTlo hThi hf hbs v
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add
      (nb p q ha's) (nb p q hc2)) (nb (p + 1) q hc3)) (nb (p + 1) q hc4)) (nb (p + 2) q hc5)
    have hsum6 := add_le_add hsum (nb p (q + 2) hc5)
    have htri := gaussTermDeriv_apply a b T a' b' T' p q s v ▸
      norm_add6_le (gaussTerm a' b T p q s v) (gaussTerm c2 b T p q s v)
        (gaussTerm c3 b T (p + 1) q s v) (gaussTerm c4 b T (p + 1) q s v)
        (gaussTerm c5 b T (p + 2) q s v) (gaussTerm c5 b T p (q + 2) s v)
    refine (htri.trans hsum6).trans_eq ?_
    dsimp only [bound, gaussBound, C0, C1, C2, E]; ring
  have h_diff : ∀ᵐ v, ∀ s ∈ ball s₀ δ,
      HasDerivAt (fun r ↦ gaussTerm a b T p q r v) (gaussTermDeriv a b T a' b' T' p q s v) s :=
    Eventually.of_forall fun v s hs ↦
      hasDerivAt_gaussTerm p q (lt_of_lt_of_le hTmin (hT_bd s hs).1).ne'
        (ha s hs) (hb s hs) (hTd s hs) v
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hδ)
    hF_meas (integrable_gaussTerm p q hT0) hF'_meas h_bound hbound_int h_diff

private lemma gaussTerm_bounds_on_ball {a b T a' b' T' : ℝ → ℝ} {s₀ r : ℝ} (hr : 0 < r)
    (hT_pos : ∀ s ∈ ball s₀ r, 0 < T s)
    (ha : ∀ s ∈ ball s₀ r, HasDerivAt a (a' s) s)
    (hb : ∀ s ∈ ball s₀ r, HasDerivAt b (b' s) s)
    (hTd : ∀ s ∈ ball s₀ r, HasDerivAt T (T' s) s)
    (ha' : ContinuousOn a' (ball s₀ r))
    (hb' : ContinuousOn b' (ball s₀ r))
    (hT' : ContinuousOn T' (ball s₀ r)) :
    ∃ δ > 0, ∃ Tmin Tmax Bmax M : ℝ,
      0 < Tmin ∧
      (∀ s ∈ ball s₀ δ, Tmin ≤ T s ∧ T s ≤ Tmax) ∧
      (∀ s ∈ ball s₀ δ, |b s| ≤ Bmax) ∧
      (∀ s ∈ ball s₀ δ, |a s| ≤ M ∧ |a' s| ≤ M ∧ |b' s| ≤ M ∧ |T' s| ≤ M) ∧
      (∀ s ∈ ball s₀ δ, HasDerivAt a (a' s) s) ∧
      (∀ s ∈ ball s₀ δ, HasDerivAt b (b' s) s) ∧
      (∀ s ∈ ball s₀ δ, HasDerivAt T (T' s) s) := by
  set δ : ℝ := r / 2; have hδ : 0 < δ := half_pos hr
  have hsub : closedBall s₀ δ ⊆ ball s₀ r := closedBall_subset_ball (half_lt_self hr)
  have hk : IsCompact (closedBall s₀ δ) := isCompact_closedBall s₀ δ
  have hne : (closedBall s₀ δ).Nonempty := nonempty_closedBall.mpr hδ.le
  have hc : ∀ {f : ℝ → ℝ}, (∀ s ∈ ball s₀ r, DifferentiableAt ℝ f s) →
      ContinuousOn f (closedBall s₀ δ) := fun hf s hs ↦
    (hf s (hsub hs)).continuousAt.continuousWithinAt
  obtain ⟨smin, hsmin_mem, hsmin⟩ :=
    hk.exists_isMinOn hne (hc fun s hs ↦ (hTd s hs).differentiableAt)
  obtain ⟨smax, _, hsmax⟩ := hk.exists_isMaxOn hne (hc fun s hs ↦ (hTd s hs).differentiableAt)
  have bound_abs : ∀ (f : ℝ → ℝ), ContinuousOn f (closedBall s₀ δ) →
      ∃ C : ℝ, ∀ s ∈ closedBall s₀ δ, |f s| ≤ C := fun f hf ↦ by
    obtain ⟨sM, _, hsM⟩ := hk.exists_isMaxOn hne hf.abs
    exact ⟨|f sM|, fun s hs ↦ hsM hs⟩
  obtain ⟨Bmax, hB⟩ := bound_abs b (hc fun s hs ↦ (hb s hs).differentiableAt)
  obtain ⟨M1, hM1⟩ := bound_abs a (hc fun s hs ↦ (ha s hs).differentiableAt)
  obtain ⟨M2, hM2⟩ := bound_abs a' (ha'.mono hsub)
  obtain ⟨M3, hM3⟩ := bound_abs b' (hb'.mono hsub)
  obtain ⟨M4, hM4⟩ := bound_abs T' (hT'.mono hsub)
  have hbsub : ball s₀ δ ⊆ closedBall s₀ δ := ball_subset_closedBall
  exact ⟨δ, hδ, T smin, T smax, Bmax, max (max M1 M2) (max M3 M4),
    hT_pos smin (hsub hsmin_mem),
    fun s hs ↦ ⟨hsmin (hbsub hs), hsmax (hbsub hs)⟩, fun s hs ↦ hB s (hbsub hs),
    fun s hs ↦ ⟨(hM1 s (hbsub hs)).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hM2 s (hbsub hs)).trans (le_trans (le_max_right _ _) (le_max_left _ _)),
      (hM3 s (hbsub hs)).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
      (hM4 s (hbsub hs)).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩,
    fun s hs ↦ ha s (hsub (hbsub hs)), fun s hs ↦ hb s (hsub (hbsub hs)),
    fun s hs ↦ hTd s (hsub (hbsub hs))⟩

/-- Compactness wrapper around `hasDerivAt_integral_gaussTerm` requiring only `0 < T`,
differentiability, and continuous derivatives on an open ball `ball s₀ r`. -/
theorem hasDerivAt_integral_gaussTerm_on_ball {a b T a' b' T' : ℝ → ℝ} (p q : ℕ)
    {s₀ r : ℝ} (hr : 0 < r)
    (hT_pos : ∀ s ∈ ball s₀ r, 0 < T s)
    (ha : ∀ s ∈ ball s₀ r, HasDerivAt a (a' s) s)
    (hb : ∀ s ∈ ball s₀ r, HasDerivAt b (b' s) s)
    (hTd : ∀ s ∈ ball s₀ r, HasDerivAt T (T' s) s)
    (ha' : ContinuousOn a' (ball s₀ r))
    (hb' : ContinuousOn b' (ball s₀ r))
    (hT' : ContinuousOn T' (ball s₀ r)) :
    Integrable (gaussTermDeriv a b T a' b' T' p q s₀) ∧
    HasDerivAt (fun s ↦ ∫ v, gaussTerm a b T p q s v)
      (∫ v, gaussTermDeriv a b T a' b' T' p q s₀ v) s₀ := by
  rcases gaussTerm_bounds_on_ball hr hT_pos ha hb hTd ha' hb' hT' with
    ⟨δ, hδ, Tmin, Tmax, Bmax, M, hTmin, hTbd, hbbd, hM, ha_d, hb_d, hTd_d⟩
  exact hasDerivAt_integral_gaussTerm p q hδ hTmin hTbd hbbd hM ha_d hb_d hTd_d

/-- Finite-sum lift of `hasDerivAt_integral_gaussTerm`. -/
theorem hasDerivAt_integral_sum_gaussTerm {ι : Type*} (I : Finset ι)
    {a b T a' b' T' : ι → ℝ → ℝ} {p q : ι → ℕ} {s₀ : ℝ}
    (h_term : ∀ i ∈ I, ∃ δ > 0, ∃ Tmin Tmax Bmax M : ℝ,
      0 < Tmin ∧
      (∀ s ∈ ball s₀ δ, Tmin ≤ T i s ∧ T i s ≤ Tmax) ∧
      (∀ s ∈ ball s₀ δ, |b i s| ≤ Bmax) ∧
      (∀ s ∈ ball s₀ δ, |a i s| ≤ M ∧ |a' i s| ≤ M ∧ |b' i s| ≤ M ∧ |T' i s| ≤ M) ∧
      (∀ s ∈ ball s₀ δ, HasDerivAt (a i) (a' i s) s) ∧
      (∀ s ∈ ball s₀ δ, HasDerivAt (b i) (b' i s) s) ∧
      (∀ s ∈ ball s₀ δ, HasDerivAt (T i) (T' i s) s)) :
    Integrable (fun v ↦ ∑ i ∈ I, gaussTermDeriv (a i) (b i) (T i) (a' i) (b' i) (T' i)
        (p i) (q i) s₀ v) ∧
    HasDerivAt (fun s ↦ ∫ v, ∑ i ∈ I, gaussTerm (a i) (b i) (T i) (p i) (q i) s v)
      (∫ v, ∑ i ∈ I, gaussTermDeriv (a i) (b i) (T i) (a' i) (b' i) (T' i)
        (p i) (q i) s₀ v) s₀ := by
  classical
  have h_each : ∀ i ∈ I,
      Integrable (gaussTermDeriv (a i) (b i) (T i) (a' i) (b' i) (T' i) (p i) (q i) s₀) ∧
      HasDerivAt (fun s ↦ ∫ v, gaussTerm (a i) (b i) (T i) (p i) (q i) s v)
        (∫ v, gaussTermDeriv (a i) (b i) (T i) (a' i) (b' i) (T' i) (p i) (q i) s₀ v) s₀ ∧
      (∀ᶠ s in 𝓝 s₀, Integrable (gaussTerm (a i) (b i) (T i) (p i) (q i) s)) := fun i hi ↦ by
    rcases h_term i hi with ⟨δ, hδ, Tmin, Tmax, Bmax, M, hTmin, hTbd, hbbd, hM, ha, hb, hTd⟩
    have hD := hasDerivAt_integral_gaussTerm (p i) (q i) hδ hTmin hTbd hbbd hM ha hb hTd
    exact ⟨hD.1, hD.2, eventually_of_mem (ball_mem_nhds s₀ hδ) fun s hs ↦
      integrable_gaussTerm (p i) (q i) (lt_of_lt_of_le hTmin (hTbd s hs).1)⟩
  have hsum_deriv := HasDerivAt.fun_sum fun i hi ↦ (h_each i hi).2.1
  rw [← integral_finsetSum I fun i hi ↦ (h_each i hi).1] at hsum_deriv
  exact ⟨integrable_finsetSum I fun i hi ↦ (h_each i hi).1, hsum_deriv.congr_of_eventuallyEq
    ((I.eventually_all.mpr fun i hi ↦ (h_each i hi).2.2).mono fun s hs ↦
      integral_finsetSum I hs)⟩

/-- Integral of a 3-term pointwise sum of integrable functions. -/
theorem integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) :
    ∫ a, f₁ a + f₂ a + f₃ a ∂μ = ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ := by
  have h₁₂ : Integrable (fun a ↦ f₁ a + f₂ a) μ := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

/-- Integral of a 4-term pointwise sum of integrable functions. -/
theorem integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ a, f₁ a + f₂ a + f₃ a + f₄ a ∂μ =
      ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ + ∫ a, f₄ a ∂μ := by
  have h₁₂ : Integrable (fun a ↦ f₁ a + f₂ a) μ := h₁.add h₂
  have h₁₂₃ : Integrable (fun a ↦ f₁ a + f₂ a + f₃ a) μ := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

/-- Integral of a 6-term pointwise sum of integrable functions. -/
theorem integral_add6 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ f₆ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ)
    (h₆ : Integrable f₆ μ) :
    ∫ a, f₁ a + f₂ a + f₃ a + f₄ a + f₅ a + f₆ a ∂μ =
      ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ + ∫ a, f₄ a ∂μ +
        ∫ a, f₅ a ∂μ + ∫ a, f₆ a ∂μ := by
  have h₁₂ : Integrable (fun a ↦ f₁ a + f₂ a) μ := h₁.add h₂
  have h₁₂₃ : Integrable (fun a ↦ f₁ a + f₂ a + f₃ a) μ := h₁₂.add h₃
  have h₁₂₃₄ : Integrable (fun a ↦ f₁ a + f₂ a + f₃ a + f₄ a) μ := h₁₂₃.add h₄
  have h₁₂₃₄₅ : Integrable (fun a ↦ f₁ a + f₂ a + f₃ a + f₄ a + f₅ a) μ := h₁₂₃₄.add h₅
  rw [integral_add h₁₂₃₄₅ h₆, integral_add h₁₂₃₄ h₅, integral_add h₁₂₃ h₄,
    integral_add h₁₂ h₃, integral_add h₁ h₂]

/-! ### 2. Smooth compressible shear-flow profile and shared reduction lemmas -/

/-- Density profile `ρ(z) = (2 + x₁)⁻¹` of the 2D shear-flow witness. -/
def shearContRho (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := (2 + z.2.2 1)⁻¹

/-- Unapplied definitional equation for `shearContRho`. -/
theorem shearContRho_def :
    shearContRho = fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ (2 + z.2.2 1)⁻¹ :=
  funext fun z ↦ shearContRho.eq_1 z

/-- Pointwise evaluation equation for `shearContRho`. -/
@[simp, grind =]
theorem shearContRho_apply (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    shearContRho z = (2 + z.2.2 1)⁻¹ := shearContRho.eq_1 z

/-- Velocity profile `u(z) = ![x₁, 0]` of the 2D shear-flow witness. -/
def shearContU (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.2.2 1, 0]

/-- Unapplied definitional equation for `shearContU`. -/
theorem shearContU_def :
    shearContU = fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![z.2.2 1, 0] :=
  funext fun z ↦ shearContU.eq_1 z

/-- Pointwise evaluation equation for `shearContU`. -/
@[simp, grind =]
theorem shearContU_apply (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    shearContU z = WithLp.toLp 2 ![z.2.2 1, 0] := shearContU.eq_1 z

/-- Temperature profile `T(z) = (2 + x₁) * (1 + (μ₀ / 2) * t₂)` of the 2D shear-flow witness. -/
def shearContT (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 + z.2.2 1) * (1 + (μ₀ / 2) * z.2.1)

/-- Unapplied definitional equation for `shearContT`. -/
theorem shearContT_def (μ₀ : ℝ) :
    shearContT μ₀ = fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (2 + z.2.2 1) * (1 + (μ₀ / 2) * z.2.1) :=
  funext fun z ↦ shearContT.eq_1 μ₀ z

/-- Pointwise evaluation equation for `shearContT`. -/
@[simp, grind =]
theorem shearContT_apply (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    shearContT μ₀ z = (2 + z.2.2 1) * (1 + (μ₀ / 2) * z.2.1) := shearContT.eq_1 μ₀ z

/-- Shorthand for the equilibrium distribution `fEq` evaluated on the shear-flow profile. -/
abbrev shearF0 (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z)

/-- Unapplied definitional equation for `shearF0`. -/
theorem shearF0_def (μ₀ : ℝ) :
    shearF0 μ₀ = fun z ↦ fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) :=
  rfl

/-- Pointwise evaluation equation for `shearF0`. -/
theorem shearF0_apply (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    shearF0 μ₀ z v = fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v :=
  rfl

/-- Shorthand for the auxiliary equilibrium distribution `gEq` evaluated on the shear-flow
profile. -/
abbrev shearG0 (split : EnergySplit) (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z)

/-- Unapplied definitional equation for `shearG0`. -/
theorem shearG0_def (split : EnergySplit) (μ₀ : ℝ) :
    shearG0 split μ₀ = fun z ↦ gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z) :=
  rfl

/-- Pointwise evaluation equation for `shearG0`. -/
theorem shearG0_apply (split : EnergySplit) (μ₀ : ℝ) (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    shearG0 split μ₀ z v =
      gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z) v :=
  rfl

/-- Expresses `(v 0)^p * (v 1)^q * fEq` with drift `(b s, 0)` as a `gaussTerm`. -/
theorem fEq_eq_gaussTerm (p q : ℕ) (ρ b T : ℝ → ℝ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (v 0) ^ p * (v 1) ^ q * fEq 2 (ρ s) (WithLp.toLp 2 ![b s, 0]) 1 (T s) v =
      gaussTerm (fun r ↦ ρ r / (2 * Real.pi * T r)) b T p q s v := by
  rw [fEq_apply, KineticTransport.maxwellian_apply, gaussTerm_apply]
  have hnorm : ‖v - WithLp.toLp 2 ![b s, 0]‖ ^ 2 = (v 0 - b s) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  rw [hnorm, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, one_mul]; ring

/-- Split-uniform algebraic form of `energyIntegrand` on `(shearF0 μ₀ z, shearG0 split μ₀ z)`. -/
theorem energyIntegrand_shearCont_eq (split : EnergySplit) (μ₀ : ℝ)
    (z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    energyIntegrand split
        (fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z))
        (gEq split 2 (shearContRho z) (shearContU z) 1 2 (shearContT μ₀ z)) v =
      (shearContT μ₀ z + (1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2) *
        fEq 2 (shearContRho z) (shearContU z) 1 (shearContT μ₀ z) v := by
  rw [energyIntegrand_eq_of_split, specificNonTransEnergy_def, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Nat.cast_ofNat]; ring

/-- Absorption of a monomial `(v 0)^p * (v 1)^q` into `gaussTermDeriv`. -/
theorem mul_gaussTermDeriv (a b T a' b' T' : ℝ → ℝ) (p0 q0 p q : ℕ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (v 0) ^ p * (v 1) ^ q * gaussTermDeriv a b T a' b' T' p0 q0 s v =
      gaussTermDeriv a b T a' b' T' (p0 + p) (q0 + q) s v := by
  simp only [gaussTermDeriv_apply, gaussTerm_apply, pow_add, pow_one]; ring

/-- Translation invariance of `fderiv` for functions depending only on coordinate `1`. -/
theorem fderiv_eq_of_depends_on_coord1 {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    {G : ℝ → ℝ} (hH : ∀ w, H w = G (w 1)) (y' y'' : EuclideanSpace ℝ (Fin 2))
    (h1 : y' 1 = y'' 1) : fderiv ℝ H y' = fderiv ℝ H y'' := by
  let c : EuclideanSpace ℝ (Fin 2) := y'' - y'
  have hc1 : c 1 = 0 := by simp [c, h1]
  have heq : (fun w ↦ H (w + c)) = H := by
    ext w; have hw1 : (w + c) 1 = w 1 := by simp [hc1]
    rw [hH, hH, hw1]
  have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := H) (x := y') c
  rw [heq, show y' + c = y'' by dsimp [c]; abel] at hcomp
  exact hcomp

/-- Vanishing of `dxCoord 0` for fields depending only on spatial coordinate `1`. -/
theorem dxCoord_zero_of_depends_on_coord1 {F : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ}
    (hF : ∀ y, F (t₁, t₂, y) = G (y 1)) : dxCoord 0 F t₁ t₂ x = 0 := by
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  by_cases hdiff : DifferentiableAt ℝ (fun y ↦ F (t₁, t₂, y)) x
  · have hline : HasDerivAt (fun r : ℝ ↦ x + r • e0) e0 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x
    have hdiff' : HasFDerivAt (fun y ↦ F (t₁, t₂, y)) (fderiv ℝ (fun y ↦ F (t₁, t₂, y)) x)
        (x + (0 : ℝ) • e0) := by simpa using hdiff.hasFDerivAt
    have hcomp := (hdiff'.comp_hasDerivAt (0 : ℝ) hline).deriv
    have hconst : (fun r : ℝ ↦ F (t₁, t₂, x + r • e0)) = fun _ ↦ F (t₁, t₂, x) := by
      ext r; rw [hF, hF]; simp [e0]
    dsimp only [Function.comp_def] at hcomp
    rw [hconst, deriv_const] at hcomp; rw [dxCoord_apply, ← hcomp]
  · rw [dxCoord_apply, fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

end Papers.arxiv_2510_04197
