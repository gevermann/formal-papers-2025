module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "A diffusion model
   of surface soil pollution based on planar finite-velocity stochastic motion with random
   lifetime", arXiv:2511.08116, https://arxiv.org/abs/2511.08116v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2511_08116.PBMLaplaceIntegral
public import Papers.arxiv_2511_08116.RandomFlight

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Light-Particle Surface Soil Pollution Model and Hypergeometric Series

Formalization of Section 5 of Alexander D. Kolesnik,
*A diffusion model of surface soil pollution based on planar finite-velocity stochastic motion
with random lifetime* (`arXiv:2511.08116`):

1. **Gamma lifetime distribution** (`lightLifetimeDensity`): the `(μ, α)`-gamma lifetime density
   `q(t) = (μ ^ α / Γ(α)) t ^ (α - 1) exp (-μ t)` for `t > 0` and `0` for `t ≤ 0`, identified with
   `ProbabilityTheory.gammaPDFReal α μ` and shown to attain its maximum at the mode
   `t = (α - 1) / μ`.
2. **Light-particle stationary pollution density** (`lightParticleDensity`): the integral
   representation `p_l(x)` specialized from `generalPollutionDensity`.
3. **Theorem 2 (`lightParticleDensity_eq_hypergeometric1F2Series`)**: repaired series expansion of
   `p_l(x)` in terms of Euler's beta function and the generalized hypergeometric function
   `${}_1F_2`, valid for `0 < λ`, `0 < μ`, `0 < c`, `2 < α` with `∀ n : ℤ, α ≠ n`, and `x ≠ 0`.
4. **Source-erratum counterexample (`asPrintedLightParticleFormula_ne_integral_at_five_halves`)**:
   explicit proof that the as-printed formula differs from `p_l(x)` at
   `λ = 1 / 10000`, `μ = 1`, `c = 1`, `α = 5 / 2`, `‖x‖ = 1 / 10`.

## Main declarations

* `Papers.arxiv_2511_08116.lightLifetimeDensity`,
  `Papers.arxiv_2511_08116.lightLifetimeDensity_eq_gammaPDFReal`,
  `Papers.arxiv_2511_08116.lightLifetimeDensity_le_at_mode`:
  `(μ, α)`-gamma lifetime density and maximality at `t = (α - 1) / μ`.
* `Papers.arxiv_2511_08116.lightParticleDensity`,
  `Papers.arxiv_2511_08116.lightParticleDensity_eq_generalPollutionDensity`:
  light-particle stationary density integral.
* `Papers.arxiv_2511_08116.lightParticleSeriesTerm`,
  `Papers.arxiv_2511_08116.lightParticleSeries`,
  `Papers.arxiv_2511_08116.lightParticleDensity_eq_hypergeometric1F2Series`:
  Theorem 2 `${}_1F_2` series representation for `p_l(x)`.
* `Papers.arxiv_2511_08116.asPrintedLightParticleSeriesTerm`,
  `Papers.arxiv_2511_08116.asPrintedLightParticleSeries`,
  `Papers.arxiv_2511_08116.asPrintedLightParticleFormula_ne_integral_at_five_halves`:
  counterexample showing the printed prefactor `2^{2-\alpha-k}` and lower parameter
  `-(2\alpha+k+1)/4` in (`\ref{eq3.0}`) fail to match `p_l(x)`.

## Source correspondence

* `RandomLifetime.tex`:
  - `\label{LifetimeDensity2}`: `lightLifetimeDensity`, `lightLifetimeDensity_eq_gammaPDFReal`,
    `lightLifetimeDensity_le_at_mode`.
  - `\label{PollutionDensity2}`: `lightParticleDensity`,
    `lightParticleDensity_eq_generalPollutionDensity`.
  - `Theorem 2`: `lightParticleSeriesTerm`, `lightParticleSeries`,
    `lightParticleDensity_eq_hypergeometric1F2Series`.

## Formalization Notes

In `RandomLifetime.tex` (Section 5, Theorem 2),
the third summand inside the bracket prints `2^{2-\alpha-k}` in place of `2` and prints the
second lower parameter of its `${}_1F_2` as `-(2\alpha+k+1)/4` in place of `-(\alpha+k-3)/2`, and
omits the non-integer hypothesis `∀ n : ℤ, α ≠ n` required for the Beta and `${}_1F_2` lower
parameters to avoid nonpositive-integer poles. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real Nat

namespace Papers.arxiv_2511_08116

/-! ### Gamma lifetime density and light-particle pollution integral -/

/-- Gamma lifetime density `q(t) = (μ ^ α / Γ(α)) t ^ (α - 1) exp (-μ t)` for `t > 0` and `0` for
`t ≤ 0` in the light-particle model. -/
def lightLifetimeDensity (alpha mu t : ℝ) : ℝ :=
  if 0 < t then (mu ^ alpha / Real.Gamma alpha) * t ^ (alpha - 1) * Real.exp (-mu * t) else 0

/-- Unfolding formula for `lightLifetimeDensity`. -/
theorem lightLifetimeDensity_def (alpha mu t : ℝ) :
    lightLifetimeDensity alpha mu t =
      if 0 < t then (mu ^ alpha / Real.Gamma alpha) * t ^ (alpha - 1) * Real.exp (-mu * t)
      else 0 := rfl

/-- Identification of `lightLifetimeDensity` with `ProbabilityTheory.gammaPDFReal` for `t ≠ 0`. -/
theorem lightLifetimeDensity_eq_gammaPDFReal (alpha mu : ℝ) {t : ℝ} (ht : t ≠ 0) :
    lightLifetimeDensity alpha mu t = ProbabilityTheory.gammaPDFReal alpha mu t := by
  rw [lightLifetimeDensity_def, ProbabilityTheory.gammaPDFReal]
  have hiff : (0 < t) ↔ (0 ≤ t) := ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h ht.symm⟩
  simp only [hiff]
  split_ifs
  · rw [show alpha - 1 = -1 + alpha by ring, show -(mu * t) = -mu * t by ring, div_eq_mul_inv]
  · rfl

/-- The `(μ, α)`-gamma lifetime density attains its global maximum at the mode `t = (α - 1) / μ`
whenever `1 < α` and `0 < μ`. -/
theorem lightLifetimeDensity_le_at_mode {alpha mu : ℝ} (halpha : 1 < alpha) (hmu : 0 < mu) (t : ℝ) :
    lightLifetimeDensity alpha mu t ≤ lightLifetimeDensity alpha mu ((alpha - 1) / mu) := by
  have ha1 : 0 < alpha - 1 := sub_pos.mpr halpha
  have ht0 : 0 < (alpha - 1) / mu := div_pos ha1 hmu
  have hga : 0 < Real.Gamma alpha := Real.Gamma_pos_of_pos (by linarith)
  have hpref : 0 < mu ^ alpha / Real.Gamma alpha := by positivity
  simp only [lightLifetimeDensity_def, ht0, ↓reduceIte]
  split_ifs with ht
  · have hlog : Real.log (t / ((alpha - 1) / mu)) ≤ t / ((alpha - 1) / mu) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ht ht0)
    have hmul_log : (alpha - 1) * Real.log (t / ((alpha - 1) / mu)) ≤
        (alpha - 1) * (t / ((alpha - 1) / mu) - 1) :=
      mul_le_mul_of_nonneg_left hlog ha1.le
    have hdiff : (alpha - 1) * (t / ((alpha - 1) / mu) - 1) =
        (-mu * ((alpha - 1) / mu)) - (-mu * t) := by
      field_simp [hmu.ne', ha1.ne']
      ring
    have hexp := Real.exp_le_exp.mpr (hmul_log.trans_eq hdiff)
    rw [mul_comm (alpha - 1), ← Real.rpow_def_of_pos (div_pos ht ht0),
      Real.div_rpow ht.le ht0.le, Real.exp_sub] at hexp
    have ht0_pow : 0 < ((alpha - 1) / mu) ^ (alpha - 1) := Real.rpow_pos_of_pos ht0 _
    have hexp_t : 0 < Real.exp (-mu * t) := Real.exp_pos _
    have hcore : t ^ (alpha - 1) * Real.exp (-mu * t) ≤
        ((alpha - 1) / mu) ^ (alpha - 1) * Real.exp (-mu * ((alpha - 1) / mu)) := by
      have h1 := (div_le_div_iff₀ ht0_pow hexp_t).mp hexp
      linarith
    nlinarith
  · positivity

/-- Stationary surface soil pollution density `p_l(x)` in the light-particle model with
speed `c`, direction-change rate `λ`, and gamma lifetime parameters `(μ, α)`. -/
def lightParticleDensity (lam mu c alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
    ∫ tau in Ioi (‖x‖ / c),
      Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
        (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))

/-- Unfolding formula for `lightParticleDensity`. -/
theorem lightParticleDensity_def (lam mu c alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lightParticleDensity lam mu c alpha x =
      (lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
        ∫ tau in Ioi (‖x‖ / c),
          Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
            (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
              Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) := rfl

/-- Radial symmetry of the light-particle stationary density `p_l(x)`. -/
theorem lightParticleDensity_radial (lam mu c alpha : ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : ‖x‖ = ‖y‖) :
    lightParticleDensity lam mu c alpha x = lightParticleDensity lam mu c alpha y := by
  simp only [lightParticleDensity_def, hxy]

/-- Specialization of `generalPollutionDensity` to the `(μ, α)`-gamma lifetime density
`lightLifetimeDensity alpha mu` for `0 < c` and `x ≠ 0`. -/
theorem lightParticleDensity_eq_generalPollutionDensity {lam mu c alpha : ℝ} (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    lightParticleDensity lam mu c alpha x =
      generalPollutionDensity lam c (lightLifetimeDensity alpha mu) x := by
  have ha_pos : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  rw [lightParticleDensity_def, generalPollutionDensity_def, ← integral_const_mul]
  have hcongr : EqOn
      (fun tau ↦ (mu ^ alpha / Real.Gamma alpha) *
        (Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
          (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))))
      (fun tau ↦ Real.exp (-lam * tau) *
        (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) *
        lightLifetimeDensity alpha mu tau) (Ioi (‖x‖ / c)) := by
    intro tau (htau : ‖x‖ / c < tau)
    simp only [lightLifetimeDensity_def, ha_pos.trans htau, ↓reduceIte]
    rw [show -(lam + mu) * tau = -lam * tau + -mu * tau by ring, Real.exp_add]
    ring
  have hlhs :
      (∫ tau in Ioi (‖x‖ / c),
        (lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
          (Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
            (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
              Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)))) =
      (lam / (2 * Real.pi * c)) *
        ∫ tau in Ioi (‖x‖ / c),
          (mu ^ alpha / Real.Gamma alpha) *
            (Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
              (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
                Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))) := by
    rw [← integral_const_mul]
    congr 1 with tau
    ring
  rw [hlhs, setIntegral_congr_fun measurableSet_Ioi hcongr]

/-! ### Theorem 2: Repaired `${}_1F_2` hypergeometric series for `p_l(x)` -/

/-- The `k`-th series summand in the repaired `${}_1F_2` representation of `p_l(x)`
(`Theorem 2`). -/
def lightParticleSeriesTerm (lam mu c alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  (lam * mu ^ alpha / (4 * Real.pi * c ^ 2 * Real.Gamma alpha)) * (lam ^ k / k.factorial) * (
    (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
      generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
        ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) -
    (lam + mu) * (‖x‖ / c) ^ (alpha + (k : ℝ)) *
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
      generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
        ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) +
    2 * (lam + mu) ^ (1 - alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
      generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
        (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2))
        ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)))

/-- Unfolding formula for `lightParticleSeriesTerm`. -/
theorem lightParticleSeriesTerm_def (lam mu c alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    lightParticleSeriesTerm lam mu c alpha x k =
      (lam * mu ^ alpha / (4 * Real.pi * c ^ 2 * Real.Gamma alpha)) * (lam ^ k / k.factorial) * (
        (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
          ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
          generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
            ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) -
        (lam + mu) * (‖x‖ / c) ^ (alpha + (k : ℝ)) *
          ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
          generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
            ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) +
        2 * (lam + mu) ^ (1 - alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
          generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
            (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2))
            ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2))) := rfl

/-- The `${}_1F_2` hypergeometric series representation of the light-particle stationary
density `p_l(x)`. -/
def lightParticleSeries (lam mu c alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' k : ℕ, lightParticleSeriesTerm lam mu c alpha x k

/-- Unfolding formula for `lightParticleSeries`. -/
theorem lightParticleSeries_def (lam mu c alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lightParticleSeries lam mu c alpha x =
      ∑' k : ℕ, lightParticleSeriesTerm lam mu c alpha x k := rfl

private noncomputable def lightSeriesIntegrand (lam mu c alpha : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (tau : ℝ) : ℝ :=
  (lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) * (lam ^ k / k.factorial) *
    (tau ^ (alpha - 1) * Real.exp (-(lam + mu) * tau) *
      (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2))

private lemma integrableOn_lightSeriesIntegrand {lam mu c alpha : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hc : 0 < c) (halpha : 0 < alpha)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ) :
    IntegrableOn (lightSeriesIntegrand lam mu c alpha x k) (Ioi (‖x‖ / c)) := by
  let a : ℝ := ‖x‖ / c
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hx) hc
  let beta : ℝ := lam + mu
  have hbeta : 0 < beta := add_pos hlam hmu
  have himg : (fun u : ℝ ↦ a * u) '' Ioi (1 : ℝ) = Ioi a := by
    ext tau; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩; nlinarith
    · intro htau
      refine ⟨a⁻¹ * tau, ?_, mul_inv_cancel_left₀ ha.ne' tau⟩
      rw [← mul_lt_mul_iff_of_pos_left ha, mul_one, mul_inv_cancel_left₀ ha.ne']
      exact htau
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h)]
  have hcongr : EqOn
      (fun u : ℝ ↦ |a * 1| • lightSeriesIntegrand lam mu c alpha x k (a * u))
      (fun u : ℝ ↦ ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
          (lam ^ k / k.factorial) * a ^ (alpha + (k : ℝ) - 1)) *
        (u ^ (alpha - 1) * Real.exp (-(a * beta) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)))
      (Ioi (1 : ℝ)) := by
    intro u (hu : 1 < u)
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    dsimp only [lightSeriesIntegrand]
    rw [mul_one, abs_of_pos ha, smul_eq_mul, Real.mul_rpow ha.le hu_pos.le,
      show (a * u) ^ 2 - a ^ 2 = a ^ 2 * (u ^ 2 - 1) by ring,
      Real.mul_rpow (sq_nonneg a) hu2.le, ← Real.rpow_natCast a 2,
      ← Real.rpow_mul ha.le]
    have ha_pow : a * (a ^ (alpha - 1) * a ^ ((2 : ℝ) * (((k : ℝ) - 1) / 2))) =
        a ^ (alpha + (k : ℝ) - 1) := by
      have h1 : a ^ ((2 : ℝ) * (((k : ℝ) - 1) / 2)) = a ^ ((k : ℝ) - 1) := by congr 1; ring
      rw [h1, ← Real.rpow_add ha]
      have h2 : a * a ^ ((alpha - 1) + ((k : ℝ) - 1)) =
          a ^ ((1 : ℝ) + ((alpha - 1) + ((k : ℝ) - 1))) := by
        rw [Real.rpow_add ha (1 : ℝ), Real.rpow_one]
      rw [h2]
      congr 1; ring
    have hexp_eq : -beta * (a * u) = -(a * beta) * u := by ring
    rw [hexp_eq]
    calc a * ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
          (lam ^ k / k.factorial) * (a ^ (alpha - 1) * u ^ (alpha - 1) *
            Real.exp (-(a * beta) * u) *
            (a ^ ((2 : ℝ) * (((k : ℝ) - 1) / 2)) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2))))
        = ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
            (lam ^ k / k.factorial) *
            (a * (a ^ (alpha - 1) * a ^ ((2 : ℝ) * (((k : ℝ) - 1) / 2))))) *
          (u ^ (alpha - 1) * Real.exp (-(a * beta) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by
            ring
      _ = ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
            (lam ^ k / k.factorial) * a ^ (alpha + (k : ℝ) - 1)) *
          (u ^ (alpha - 1) * Real.exp (-(a * beta) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by
            rw [ha_pow]
  have hmul : IntegrableOn
      (fun u : ℝ ↦ ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
          (lam ^ k / k.factorial) * a ^ (alpha + (k : ℝ) - 1)) *
        (u ^ (alpha - 1) * Real.exp (-(a * beta) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)))
      (Ioi (1 : ℝ)) :=
    (integrableOn_lightUnit k halpha (mul_pos ha hbeta)).const_mul _
  exact hmul.congr_fun hcongr.symm measurableSet_Ioi

private lemma integral_lightSeriesIntegrand {lam mu c alpha : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hc : 0 < c) (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ) :
    (∫ tau in Ioi (‖x‖ / c), lightSeriesIntegrand lam mu c alpha x k tau) =
      lightParticleSeriesTerm lam mu c alpha x k := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have hbeta : 0 < lam + mu := add_pos hlam hmu
  dsimp only [lightSeriesIntegrand]
  rw [integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow_sub_sq k ha hbeta halpha hnonint,
    lightParticleSeriesTerm_def]
  have ha_pow2 : (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) * ((‖x‖ / c) * (lam + mu)) =
      (lam + mu) * (‖x‖ / c) ^ (alpha + (k : ℝ)) := by
    calc (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) * ((‖x‖ / c) * (lam + mu))
        = (lam + mu) * ((‖x‖ / c) ^ (alpha + (k : ℝ) - 1) * (‖x‖ / c) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (lam + mu) * (‖x‖ / c) ^ ((alpha + (k : ℝ) - 1) + 1) := by
          rw [← Real.rpow_add ha]
      _ = (lam + mu) * (‖x‖ / c) ^ (alpha + (k : ℝ)) := by congr 2; ring
  have ha_pow3 : (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
      (2 * ((‖x‖ / c) * (lam + mu)) ^ (1 - alpha - (k : ℝ))) =
      2 * (lam + mu) ^ (1 - alpha - (k : ℝ)) := by
    rw [Real.mul_rpow ha.le hbeta.le]
    calc (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
          (2 * ((‖x‖ / c) ^ (1 - alpha - (k : ℝ)) * (lam + mu) ^ (1 - alpha - (k : ℝ))))
        = 2 * ((‖x‖ / c) ^ (alpha + (k : ℝ) - 1) * (‖x‖ / c) ^ (1 - alpha - (k : ℝ))) *
            (lam + mu) ^ (1 - alpha - (k : ℝ)) := by ring
      _ = 2 * (‖x‖ / c) ^ ((alpha + (k : ℝ) - 1) + (1 - alpha - (k : ℝ))) *
            (lam + mu) ^ (1 - alpha - (k : ℝ)) := by rw [← Real.rpow_add ha]
      _ = 2 * (lam + mu) ^ (1 - alpha - (k : ℝ)) := by
            have hz : (alpha + (k : ℝ) - 1) + (1 - alpha - (k : ℝ)) = 0 := by ring
            rw [hz, Real.rpow_zero]; ring
  have harg : (‖x‖ / c) ^ 2 * (lam + mu) ^ 2 / 4 = (lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2) := by
    field_simp [hc.ne']
  rw [harg]
  calc (lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) * (lam ^ k / k.factorial) *
        ((1 / 2 : ℝ) * (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
          (ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
              generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
                ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) -
            (‖x‖ / c) * (lam + mu) *
              ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
              generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
                ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) +
            2 * ((‖x‖ / c) * (lam + mu)) ^ (1 - alpha - (k : ℝ)) *
              Real.Gamma (alpha + (k : ℝ) - 1) *
              generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
                (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2))
                ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2))))
      = (lam * mu ^ alpha / (4 * Real.pi * c ^ 2 * Real.Gamma alpha)) * (lam ^ k / k.factorial) * (
          (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
            ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
            generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
              ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) -
          ((‖x‖ / c) ^ (alpha + (k : ℝ) - 1) * ((‖x‖ / c) * (lam + mu))) *
            ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
            generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
              ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) +
          ((‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
              (2 * ((‖x‖ / c) * (lam + mu)) ^ (1 - alpha - (k : ℝ)))) *
            Real.Gamma (alpha + (k : ℝ) - 1) *
            generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
              (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2))
              ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2))) := by ring
    _ = (lam * mu ^ alpha / (4 * Real.pi * c ^ 2 * Real.Gamma alpha)) * (lam ^ k / k.factorial) * (
          (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
            ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
            generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
              ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) -
          (lam + mu) * (‖x‖ / c) ^ (alpha + (k : ℝ)) *
            ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
            generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
              ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) +
          2 * (lam + mu) ^ (1 - alpha - (k : ℝ)) * Real.Gamma (alpha + (k : ℝ) - 1) *
            generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
              (-((alpha + (k : ℝ) - 2) / 2)) (-((alpha + (k : ℝ) - 3) / 2))
              ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2))) := by
          rw [ha_pow2, ha_pow3]

private lemma lightSeriesIntegrand_pos {lam mu c alpha : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) (halpha : 0 < alpha) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ)
    {tau : ℝ} (htau : ‖x‖ / c < tau) :
    0 < lightSeriesIntegrand lam mu c alpha x k tau := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have hsub : 0 < tau ^ 2 - (‖x‖ / c) ^ 2 := by nlinarith
  have hga : 0 < Real.Gamma alpha := Real.Gamma_pos_of_pos halpha
  dsimp only [lightSeriesIntegrand]
  exact mul_pos (mul_pos (by positivity) (by positivity))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (ha.trans htau) _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hsub _))

/-- Strict positivity of each `lightParticleSeriesTerm` for `0 < λ`, `0 < μ`, `0 < c`, `0 < α`
with `∀ n : ℤ, α ≠ n`, and `x ≠ 0`. -/
theorem lightParticleSeriesTerm_pos {lam mu c alpha : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) (halpha : 0 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ) :
    0 < lightParticleSeriesTerm lam mu c alpha x k := by
  rw [← integral_lightSeriesIntegrand hlam hmu hc halpha hnonint hx k]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_lightSeriesIntegrand hlam hmu hc halpha hx k)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with tau (htau : ‖x‖ / c < tau)
    exact (lightSeriesIntegrand_pos hlam hmu hc halpha hx k htau).le
  · have hsub : Ioi (‖x‖ / c) ⊆ Function.support (lightSeriesIntegrand lam mu c alpha x k) := by
      intro tau (htau : ‖x‖ / c < tau)
      exact (lightSeriesIntegrand_pos hlam hmu hc halpha hx k htau).ne'
    calc volume (Function.support (lightSeriesIntegrand lam mu c alpha x k) ∩ Ioi (‖x‖ / c))
        = volume (Ioi (‖x‖ / c)) := by rw [inter_eq_right.mpr hsub]
      _ = ⊤ := Real.volume_Ioi
      _ > 0 := by norm_num

private lemma integrableOn_lightFullIntegrand {lam mu c alpha : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hc : 0 < c) (halpha : 0 < alpha)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    IntegrableOn
      (fun tau : ℝ ↦ (lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
        (Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
          (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))))
      (Ioi (‖x‖ / c)) := by
  let a : ℝ := ‖x‖ / c
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hx) hc
  have himg : (fun u : ℝ ↦ a * u) '' Ioi (1 : ℝ) = Ioi a := by
    ext tau; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩; nlinarith
    · intro htau
      refine ⟨a⁻¹ * tau, ?_, mul_inv_cancel_left₀ ha.ne' tau⟩
      rw [← mul_lt_mul_iff_of_pos_left ha, mul_one, mul_inv_cancel_left₀ ha.ne']
      exact htau
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h)]
  have hbase : IntegrableOn
      (fun u : ℝ ↦ ((lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
          a ^ (alpha - 1) * (a / ‖x‖)) *
        (u ^ (alpha - 1) * Real.exp (-(a * mu) * u) *
          (u ^ 2 - 1) ^ ((((0 : ℕ) : ℝ) - 1) / 2)))
      (Ioi (1 : ℝ)) :=
    (integrableOn_lightUnit 0 halpha (mul_pos ha hmu)).const_mul _
  refine hbase.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have hu2 : 0 < u ^ 2 - 1 := by nlinarith
  have hga : 0 < Real.Gamma alpha := Real.Gamma_pos_of_pos halpha
  have hrad : c ^ 2 * (a * u) ^ 2 - ‖x‖ ^ 2 = (‖x‖ * Real.sqrt (u ^ 2 - 1)) ^ 2 := by
    dsimp only [a]
    rw [mul_pow, mul_pow, Real.sq_sqrt hu2.le]
    field_simp [hc.ne']
  have hsqrt : Real.sqrt (c ^ 2 * (a * u) ^ 2 - ‖x‖ ^ 2) = ‖x‖ * Real.sqrt (u ^ 2 - 1) := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hsqrt_le : Real.sqrt (u ^ 2 - 1) ≤ u := by
    calc Real.sqrt (u ^ 2 - 1) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = u := Real.sqrt_sq hu_pos.le
  have hexp_le : Real.exp (-(lam + mu) * (a * u) + (lam / c) * (‖x‖ * Real.sqrt (u ^ 2 - 1))) ≤
      Real.exp (-(a * mu) * u) := by
    rw [Real.exp_le_exp]
    have h1 : (lam / c) * (‖x‖ * Real.sqrt (u ^ 2 - 1)) ≤ lam * (a * u) := by
      dsimp only [a]
      calc (lam / c) * (‖x‖ * Real.sqrt (u ^ 2 - 1))
          = lam * ((‖x‖ / c) * Real.sqrt (u ^ 2 - 1)) := by ring
        _ ≤ lam * ((‖x‖ / c) * u) := by gcongr
    linarith
  have hpow_r : (u ^ 2 - 1) ^ ((((0 : ℕ) : ℝ) - 1) / 2) = (Real.sqrt (u ^ 2 - 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu2.le]
    congr 1; push_cast; ring
  rw [mul_one, abs_of_pos ha, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (by rw [hsqrt]; positivity), hsqrt, hpow_r, Real.mul_rpow ha.le hu_pos.le]
  calc a * ((lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
        (Real.exp (-(lam + mu) * (a * u)) * (a ^ (alpha - 1) * u ^ (alpha - 1)) *
          (Real.exp ((lam / c) * (‖x‖ * Real.sqrt (u ^ 2 - 1))) /
            (‖x‖ * Real.sqrt (u ^ 2 - 1)))))
      = ((lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
          a ^ (alpha - 1) * (a / ‖x‖)) *
          (u ^ (alpha - 1) *
            Real.exp (-(lam + mu) * (a * u) + (lam / c) * (‖x‖ * Real.sqrt (u ^ 2 - 1))) *
            (Real.sqrt (u ^ 2 - 1))⁻¹) := by
          rw [Real.exp_add]; ring
    _ ≤ ((lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
          a ^ (alpha - 1) * (a / ‖x‖)) *
          (u ^ (alpha - 1) * Real.exp (-(a * mu) * u) * (Real.sqrt (u ^ 2 - 1))⁻¹) := by
          gcongr

private lemma hasSum_lightParticleSeriesTerm {lam mu c alpha : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hc : 0 < c) (halpha : 2 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasSum (lightParticleSeriesTerm lam mu c alpha x) (lightParticleDensity lam mu c alpha x) := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have hga : 0 < Real.Gamma alpha := Real.Gamma_pos_of_pos (by linarith)
  have hsum_int := hasSum_integral_of_nonneg_le
    (μ := volume.restrict (Ioi (‖x‖ / c)))
    (F := lightSeriesIntegrand lam mu c alpha x)
    (f := fun tau : ℝ ↦ (lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
      (Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
        (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))))
    (fun k ↦ by unfold lightSeriesIntegrand; fun_prop)
    (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with tau (htau : ‖x‖ / c < tau)
      exact (lightSeriesIntegrand_pos hlam hmu hc (by linarith) hx k htau).le)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with tau (htau : ‖x‖ / c < tau)
      have hsub : 0 < tau ^ 2 - (‖x‖ / c) ^ 2 := by nlinarith
      have hrad : c ^ 2 * tau ^ 2 - ‖x‖ ^ 2 = c ^ 2 * (tau ^ 2 - (‖x‖ / c) ^ 2) := by
        field_simp [hc.ne']
      have hsqrt : Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2) =
          c * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) := by
        rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      have hs := (real_hasSum_exp (lam * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2))).mul_left
        ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
          tau ^ (alpha - 1) * Real.exp (-(lam + mu) * tau) /
          Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2))
      have hfun : (fun k : ℕ ↦ ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
          tau ^ (alpha - 1) * Real.exp (-(lam + mu) * tau) /
          Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) *
          ((lam * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) ^ k / k.factorial)) =
          fun k : ℕ ↦ lightSeriesIntegrand lam mu c alpha x k tau := by
        ext k
        dsimp only [lightSeriesIntegrand]
        have hpow_rad : Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ^ k /
            Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) =
            (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2) := by
          calc Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ^ k / Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)
              = ((tau ^ 2 - (‖x‖ / c) ^ 2) ^ (1 / 2 : ℝ)) ^ k *
                  ((tau ^ 2 - (‖x‖ / c) ^ 2) ^ (1 / 2 : ℝ))⁻¹ := by
                rw [Real.sqrt_eq_rpow, div_eq_mul_inv]
            _ = (tau ^ 2 - (‖x‖ / c) ^ 2) ^ ((1 / 2 : ℝ) * (k : ℝ)) *
                  (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hsub.le, ← Real.rpow_neg hsub.le]
            _ = (tau ^ 2 - (‖x‖ / c) ^ 2) ^ ((1 / 2 : ℝ) * (k : ℝ) + -(1 / 2 : ℝ)) :=
                (Real.rpow_add hsub _ _).symm
            _ = (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2) := by congr 1; ring
        have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
        have hsq_ne : Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
        rw [mul_pow]
        calc lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha) *
                tau ^ (alpha - 1) * Real.exp (-(lam + mu) * tau) /
                Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) *
                (lam ^ k * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ^ k / k.factorial)
            = (lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
                (lam ^ k / k.factorial) *
                (tau ^ (alpha - 1) * Real.exp (-(lam + mu) * tau) *
                  (Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ^ k /
                    Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2))) := by
              field_simp [hc.ne', Real.pi_ne_zero, hga.ne', hk_ne, hsq_ne]
          _ = (lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
                (lam ^ k / k.factorial) *
                (tau ^ (alpha - 1) * Real.exp (-(lam + mu) * tau) *
                  (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2)) := by
              rw [hpow_rad]
      have hrhs : ((lam * mu ^ alpha / (2 * Real.pi * c ^ 2 * Real.Gamma alpha)) *
          tau ^ (alpha - 1) * Real.exp (-(lam + mu) * tau) /
          Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) *
          Real.exp (lam * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) =
          (lam * mu ^ alpha / (2 * Real.pi * c * Real.Gamma alpha)) *
            (Real.exp (-(lam + mu) * tau) * tau ^ (alpha - 1) *
              (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
                Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))) := by
        rw [hsqrt]
        have hsq_ne : Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
        have hexp_eq : (lam / c) * (c * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) =
            lam * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) := by field_simp [hc.ne']
        rw [hexp_eq]
        field_simp [hc.ne', Real.pi_ne_zero, hga.ne', hsq_ne]
      rw [← hfun, ← hrhs]
      exact hs)
    (integrableOn_lightFullIntegrand hlam hmu hc (by linarith) hx)
  rw [lightParticleDensity_def, ← integral_const_mul]
  exact hsum_int.congr_fun fun k ↦
    (integral_lightSeriesIntegrand hlam hmu hc (by linarith) hnonint hx k).symm

/-- Summability of the `${}_1F_2` hypergeometric series for `p_l(x)` when `0 < λ`, `0 < μ`,
`0 < c`, `2 < α` with `∀ n : ℤ, α ≠ n`, and `x ≠ 0`. -/
theorem lightParticleSeries_summable {lam mu c alpha : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) (halpha : 2 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Summable (lightParticleSeriesTerm lam mu c alpha x) :=
  (hasSum_lightParticleSeriesTerm hlam hmu hc halpha hnonint hx).summable

/-- **Theorem 2 (`\label{eq3.0}`, repaired)**: for `0 < λ`, `0 < μ`, `0 < c`, `2 < α` with
`∀ n : ℤ, α ≠ n`, and `x ≠ 0`, the light-particle stationary pollution density `p_l(x)` equals
the `${}_1F_2` hypergeometric series `lightParticleSeries lam mu c alpha x`. -/
theorem lightParticleDensity_eq_hypergeometric1F2Series {lam mu c alpha : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hc : 0 < c) (halpha : 2 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    lightParticleDensity lam mu c alpha x = lightParticleSeries lam mu c alpha x :=
  (hasSum_lightParticleSeriesTerm hlam hmu hc halpha hnonint hx).tsum_eq.symm

/-- Strict positivity of `lightParticleDensity lam mu c alpha x` for `0 < λ`, `0 < μ`, `0 < c`,
`2 < α` with `∀ n : ℤ, α ≠ n`, and `x ≠ 0`. -/
theorem lightParticleDensity_pos {lam mu c alpha : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) (halpha : 2 < alpha) (hnonint : ∀ n : ℤ, alpha ≠ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < lightParticleDensity lam mu c alpha x := by
  rw [lightParticleDensity_eq_hypergeometric1F2Series hlam hmu hc halpha hnonint hx,
    lightParticleSeries_def]
  exact (lightParticleSeries_summable hlam hmu hc halpha hnonint hx).tsum_pos
    (fun k ↦ (lightParticleSeriesTerm_pos hlam hmu hc (by linarith) hnonint hx k).le) 0
    (lightParticleSeriesTerm_pos hlam hmu hc (by linarith) hnonint hx 0)

/-! ### Source-erratum counterexample for the as-printed formula -/

/-- As-printed `k`-th series summand in `Theorem 2` (`\label{eq3.0}` of
`RandomLifetime.tex`), containing the printed prefactor
`2 ^ (2 - α - k)` and lower `${}_1F_2` parameter `-(2 * α + k + 1) / 4` in the third
summand. -/
def asPrintedLightParticleSeriesTerm (lam mu c alpha : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  (lam * mu ^ alpha / (4 * Real.pi * c ^ 2 * Real.Gamma alpha)) * (lam ^ k / k.factorial) * (
    (‖x‖ / c) ^ (alpha + (k : ℝ) - 1) *
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ) - 1) / 2)) *
      generalizedHypergeometric1F2 (alpha / 2) (1 / 2) ((alpha + (k : ℝ) + 1) / 2)
        ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) -
    (lam + mu) * (‖x‖ / c) ^ (alpha + (k : ℝ)) *
      ProbabilityTheory.beta (((k : ℝ) + 1) / 2) (-((alpha + (k : ℝ)) / 2)) *
      generalizedHypergeometric1F2 ((1 + alpha) / 2) (3 / 2) ((alpha + (k : ℝ)) / 2 + 1)
        ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)) +
    2 ^ (2 - alpha - (k : ℝ)) * (lam + mu) ^ (1 - alpha - (k : ℝ)) *
      Real.Gamma (alpha + (k : ℝ) - 1) *
      generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
        (-((alpha + (k : ℝ) - 3) / 2)) (-((2 * alpha + (k : ℝ) + 1) / 4))
        ((lam + mu) ^ 2 * ‖x‖ ^ 2 / (4 * c ^ 2)))

/-- As-printed `${}_1F_2` hypergeometric series from `Theorem 2`. -/
def asPrintedLightParticleSeries (lam mu c alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' k : ℕ, asPrintedLightParticleSeriesTerm lam mu c alpha x k

/-- Existence of a planar point `x ∈ EuclideanSpace ℝ (Fin 2)` at radial distance `‖x‖ = 1 / 10`. -/
theorem exists_norm_eq_one_tenth : ∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 / 10 := by
  refine ⟨WithLp.toLp 2 (![1 / 10, 0] : Fin 2 → ℝ), ?_⟩
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  exact Real.sqrt_sq (by norm_num)

private def hypergeometric1F2Term (xi eta zeta w : ℝ) (m : ℕ) : ℝ :=
  (ascPochhammer ℝ m).eval xi /
    ((ascPochhammer ℝ m).eval eta * (ascPochhammer ℝ m).eval zeta) *
  (w ^ m / m.factorial)

private lemma hypergeometric1F2_term_bound {xi eta zeta w : ℝ} {k : ℕ} (hw0 : 0 ≤ w)
    (hxi : ∀ j : ℕ, |xi + (j : ℝ)| ≤ (k : ℝ) + 1 + (j : ℝ))
    (heta : ∀ j : ℕ, eta + (j : ℝ) ≠ 0 → 1 / 4 ≤ |eta + (j : ℝ)|)
    (hzeta : ∀ j : ℕ, zeta + (j : ℝ) ≠ 0 → 1 / 4 ≤ |zeta + (j : ℝ)|) (m : ℕ) :
    |hypergeometric1F2Term xi eta zeta w m| ≤ ((k + m).choose m : ℝ) * (16 * w) ^ m := by
  induction m with
  | zero => simp [hypergeometric1F2Term]
  | succ m ih =>
    dsimp only [hypergeometric1F2Term] at ih ⊢
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    by_cases h1 : eta + (m : ℝ) = 0
    · rw [h1]
      simp only [mul_zero, div_zero, zero_mul, abs_zero]
      positivity
    · by_cases h2 : zeta + (m : ℝ) = 0
      · rw [h2]
        simp only [mul_zero, zero_mul, div_zero, abs_zero]
        positivity
      · have he1 : 0 < |eta + (m : ℝ)| := lt_of_lt_of_le (by norm_num) (heta m h1)
        have he2 : 0 < |zeta + (m : ℝ)| := lt_of_lt_of_le (by norm_num) (hzeta m h2)
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep_fac : |xi + (m : ℝ)| / (|eta + (m : ℝ)| * |zeta + (m : ℝ)|) *
            (w / ((m : ℝ) + 1)) ≤ (((k : ℝ) + 1 + (m : ℝ)) / ((m : ℝ) + 1)) * (16 * w) := by
          have hq : |xi + (m : ℝ)| / (|eta + (m : ℝ)| * |zeta + (m : ℝ)|) ≤
              ((k : ℝ) + 1 + (m : ℝ)) / ((1 / 4 : ℝ) * (1 / 4 : ℝ)) :=
            div_le_div₀ (by positivity) (hxi m) (by positivity)
              (mul_le_mul (heta m h1) (hzeta m h2) (by norm_num) (by positivity))
          calc |xi + (m : ℝ)| / (|eta + (m : ℝ)| * |zeta + (m : ℝ)|) * (w / ((m : ℝ) + 1))
              ≤ (((k : ℝ) + 1 + (m : ℝ)) / ((1 / 4 : ℝ) * (1 / 4 : ℝ))) *
                  (w / ((m : ℝ) + 1)) := by gcongr
            _ = (((k : ℝ) + 1 + (m : ℝ)) / ((m : ℝ) + 1)) * (16 * w) := by ring
        have hchoose : ((k + m).choose m : ℝ) * (((k : ℝ) + 1 + (m : ℝ)) / ((m : ℝ) + 1)) =
            ((k + (m + 1)).choose (m + 1) : ℝ) := by
          have hbin : ∀ a b : ℕ, (b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b := by
            intro a
            induction a with
            | zero =>
              intro b
              cases b with
              | zero => simp
              | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 1 + 1)]
            | succ a iha =>
              intro b
              cases b with
              | zero => simp
              | succ b =>
                rw [Nat.choose_succ_succ (a + 1) (b + 1), Nat.choose_succ_succ a b, mul_add]
                have h1 := iha (b + 1)
                have h2 := iha b
                rw [Nat.choose_succ_succ a b] at h2
                simp only [Nat.succ_eq_add_one] at h1 h2 ⊢
                linarith
          have hnat : (m + 1) * (k + (m + 1)).choose (m + 1) = (k + 1 + m) * (k + m).choose m := by
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hbin (k + m) m
          have hcast : ((m : ℝ) + 1) * ((k + (m + 1)).choose (m + 1) : ℝ) =
              ((k : ℝ) + 1 + (m : ℝ)) * ((k + m).choose m : ℝ) := by
            exact_mod_cast hnat
          field_simp [hm1.ne']
          linarith
        have hfac_ne : |(m.factorial : ℝ)| ≠ 0 := by positivity
        calc |((ascPochhammer ℝ m).eval xi * (xi + (m : ℝ))) /
                (((ascPochhammer ℝ m).eval eta * (eta + (m : ℝ))) *
                  ((ascPochhammer ℝ m).eval zeta * (zeta + (m : ℝ)))) *
              (w ^ m * w / (((m : ℝ) + 1) * m.factorial))|
            = (|(ascPochhammer ℝ m).eval xi /
                  ((ascPochhammer ℝ m).eval eta * (ascPochhammer ℝ m).eval zeta) *
                (w ^ m / m.factorial)|) *
              (|xi + (m : ℝ)| / (|eta + (m : ℝ)| * |zeta + (m : ℝ)|) *
                (w / ((m : ℝ) + 1))) := by
              simp only [abs_div, abs_mul, abs_of_nonneg hw0, abs_of_pos hm1]
              field_simp [hm1.ne', hfac_ne]
          _ ≤ (((k + m).choose m : ℝ) * (16 * w) ^ m) *
                ((((k : ℝ) + 1 + (m : ℝ)) / ((m : ℝ) + 1)) * (16 * w)) :=
              mul_le_mul ih hstep_fac (by positivity) (by positivity)
          _ = (((k + m).choose m : ℝ) * (((k : ℝ) + 1 + (m : ℝ)) / ((m : ℝ) + 1))) *
                ((16 * w) ^ m * (16 * w)) := by ring
          _ = ((k + (m + 1)).choose (m + 1) : ℝ) * (16 * w) ^ (m + 1) := by
              rw [hchoose, pow_succ]

private lemma norm_1F2_le_of_quarter_denom {xi eta zeta w : ℝ} {k : ℕ}
    (hw0 : 0 ≤ w) (hw : 32 * w ≤ 1 / 8)
    (hxi : ∀ j : ℕ, |xi + (j : ℝ)| ≤ (k : ℝ) + 1 + (j : ℝ))
    (heta : ∀ j : ℕ, eta + (j : ℝ) ≠ 0 → 1 / 4 ≤ |eta + (j : ℝ)|)
    (hzeta : ∀ j : ℕ, zeta + (j : ℝ) ≠ 0 → 1 / 4 ≤ |zeta + (j : ℝ)|) :
    |generalizedHypergeometric1F2 xi eta zeta w| ≤ 2 * (2 : ℝ) ^ k := by
  have hgeom : Summable fun m : ℕ ↦ (2 : ℝ) ^ k * (1 / 8 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ m : ℕ,
      ‖hypergeometric1F2Term xi eta zeta w m‖ ≤ (2 : ℝ) ^ k * (1 / 8 : ℝ) ^ m := by
    intro m
    rw [Real.norm_eq_abs]
    have hch : ((k + m).choose m : ℝ) ≤ (2 : ℝ) ^ (k + m) := by
      exact_mod_cast Nat.choose_le_two_pow (k + m) m
    calc |hypergeometric1F2Term xi eta zeta w m|
        ≤ ((k + m).choose m : ℝ) * (16 * w) ^ m :=
          hypergeometric1F2_term_bound hw0 hxi heta hzeta m
      _ ≤ (2 : ℝ) ^ (k + m) * (16 * w) ^ m := by gcongr
      _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ m * (16 * w) ^ m) := by rw [pow_add]; ring
      _ = (2 : ℝ) ^ k * (32 * w) ^ m := by rw [← mul_pow]; congr 1; ring
      _ ≤ (2 : ℝ) ^ k * (1 / 8 : ℝ) ^ m := by gcongr
  have hnorm_sum : Summable fun m : ℕ ↦ ‖hypergeometric1F2Term xi eta zeta w m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  rw [generalizedHypergeometric1F2_def, ← Real.norm_eq_abs]
  change ‖∑' m : ℕ, hypergeometric1F2Term xi eta zeta w m‖ ≤ 2 * (2 : ℝ) ^ k
  calc ‖∑' m : ℕ, hypergeometric1F2Term xi eta zeta w m‖
      ≤ ∑' m : ℕ, ‖hypergeometric1F2Term xi eta zeta w m‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (2 : ℝ) ^ k * (1 / 8 : ℝ) ^ m :=
        hnorm_sum.tsum_le_tsum hterm hgeom
    _ = (2 : ℝ) ^ k * (1 - (1 / 8 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 2 * (2 : ℝ) ^ k := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

private lemma one_sub_one_tenth_le_1F2_zero {xi eta zeta w : ℝ}
    (hw0 : 0 ≤ w) (hw : 16 * w ≤ 1 / 16)
    (hxi : ∀ j : ℕ, |xi + (j : ℝ)| ≤ 1 + (j : ℝ))
    (heta : ∀ j : ℕ, eta + (j : ℝ) ≠ 0 → 1 / 4 ≤ |eta + (j : ℝ)|)
    (hzeta : ∀ j : ℕ, zeta + (j : ℝ) ≠ 0 → 1 / 4 ≤ |zeta + (j : ℝ)|) :
    9 / 10 ≤ generalizedHypergeometric1F2 xi eta zeta w ∧
      generalizedHypergeometric1F2 xi eta zeta w ≤ 11 / 10 := by
  have hgeom : Summable fun m : ℕ ↦ (1 / 16 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf_le : ∀ m : ℕ, ‖hypergeometric1F2Term xi eta zeta w m‖ ≤ (1 / 16 : ℝ) ^ m := fun m ↦ by
    rw [Real.norm_eq_abs]
    have h0 := hypergeometric1F2_term_bound (k := 0) hw0 (by simpa using hxi) heta hzeta m
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul] at h0
    exact h0.trans (pow_le_pow_left₀ (by positivity) hw m)
  have hf_sum : Summable (hypergeometric1F2Term xi eta zeta w) := hgeom.of_norm_bounded hf_le
  have htail : |∑' m : ℕ, hypergeometric1F2Term xi eta zeta w (m + 1)| ≤ 1 / 10 := by
    have hshift : Summable fun m : ℕ ↦ (1 / 16 : ℝ) ^ (m + 1) :=
      (summable_nat_add_iff 1).mpr hgeom
    have hf_shift : Summable fun m : ℕ ↦ hypergeometric1F2Term xi eta zeta w (m + 1) :=
      (summable_nat_add_iff 1).mpr hf_sum
    have hfnorm_shift : Summable fun m : ℕ ↦ ‖hypergeometric1F2Term xi eta zeta w (m + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hf_le (m + 1)) hshift
    rw [← Real.norm_eq_abs]
    calc ‖∑' m : ℕ, hypergeometric1F2Term xi eta zeta w (m + 1)‖
        ≤ ∑' m : ℕ, ‖hypergeometric1F2Term xi eta zeta w (m + 1)‖ :=
          norm_tsum_le_tsum_norm hfnorm_shift
      _ ≤ ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) :=
          hfnorm_shift.tsum_le_tsum (fun m ↦ hf_le (m + 1)) hshift
      _ = (1 / 16 : ℝ) * (1 - (1 / 16 : ℝ))⁻¹ := by
          simp_rw [pow_succ']
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ 1 / 10 := by norm_num
  rw [generalizedHypergeometric1F2_def]
  change 9 / 10 ≤ ∑' m : ℕ, hypergeometric1F2Term xi eta zeta w m ∧
    ∑' m : ℕ, hypergeometric1F2Term xi eta zeta w m ≤ 11 / 10
  rw [← hf_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hf0 : hypergeometric1F2Term xi eta zeta w 0 = 1 := by simp [hypergeometric1F2Term]
  rw [hf0]
  have habs := abs_le.mp htail
  constructor <;> linarith

private lemma quarter_le_abs_div_four (n : ℤ) (hn : n ≠ 0) : (1 / 4 : ℝ) ≤ |(n : ℝ) / 4| := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have h1 : (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hn
    simpa [Int.cast_abs] using h1
  linarith

private lemma gamma_five_halves_add_le (k : ℕ) :
    Real.Gamma (5 / 2 + (k : ℝ) - 1) ≤ ((k + 2).factorial : ℝ) := by
  induction k with
  | zero =>
    have h1 : Real.Gamma (5 / 2 + ((0 : ℕ) : ℝ) - 1) = (1 / 2) * Real.sqrt Real.pi := by
      rw [Nat.cast_zero, show (5 / 2 : ℝ) + 0 - 1 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi ≤ 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
    rw [h1]
    norm_num
    linarith
  | succ k ih =>
    have hstep : 5 / 2 + ((k + 1 : ℕ) : ℝ) - 1 = (5 / 2 + (k : ℝ) - 1) + 1 := by
      push_cast; ring
    have hpos : 0 < 5 / 2 + (k : ℝ) - 1 := by
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    rw [hstep, Real.Gamma_add_one hpos.ne']
    have hle1 : 5 / 2 + (k : ℝ) - 1 ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
    have hga_nn : 0 ≤ Real.Gamma (5 / 2 + (k : ℝ) - 1) :=
      (Real.Gamma_pos_of_pos hpos).le
    calc (5 / 2 + (k : ℝ) - 1) * Real.Gamma (5 / 2 + (k : ℝ) - 1)
        ≤ ((k + 3 : ℕ) : ℝ) * ((k + 2).factorial : ℝ) :=
          mul_le_mul hle1 ih hga_nn (by positivity)
      _ = ((k + 1 + 2).factorial : ℝ) := by
          have heq : k + 1 + 2 = (k + 2) + 1 := by omega
          rw [heq]
          exact_mod_cast (Nat.factorial_succ (k + 2)).symm

private def counterexampleDiffTerm (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  lightParticleSeriesTerm (1 / 10000) 1 1 (5 / 2) x k -
    asPrintedLightParticleSeriesTerm (1 / 10000) 1 1 (5 / 2) x k

/-- **Counterexample to the as-printed series**: for `λ = 1 / 10000`, `μ = 1`,
`c = 1`, `α = 5 / 2`, and any `x ∈ EuclideanSpace ℝ (Fin 2)` with `‖x‖ = 1 / 10`, the
as-printed series `asPrintedLightParticleSeries` does not equal `lightParticleDensity`. -/
theorem asPrintedLightParticleFormula_ne_integral_at_five_halves
    {x : EuclideanSpace ℝ (Fin 2)} (hx_norm : ‖x‖ = 1 / 10) :
    asPrintedLightParticleSeries (1 / 10000) 1 1 (5 / 2) x ≠
      lightParticleDensity (1 / 10000) 1 1 (5 / 2) x := by
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnonint : ∀ n : ℤ, (5 / 2 : ℝ) ≠ n := fun n h ↦ by
    have : (5 : ℝ) = (2 * n : ℤ) := by push_cast; linarith
    have : (5 : ℤ) = 2 * n := by exact_mod_cast this
    omega
  rw [lightParticleDensity_eq_hypergeometric1F2Series (by norm_num) one_pos one_pos
    (by norm_num) hnonint hx]
  intro heq
  have hsumm_true : Summable (lightParticleSeriesTerm (1 / 10000) 1 1 (5 / 2) x) :=
    lightParticleSeries_summable (by norm_num) one_pos one_pos (by norm_num) hnonint hx
  have hsumm_print : Summable (asPrintedLightParticleSeriesTerm (1 / 10000) 1 1 (5 / 2) x) := by
    by_contra hnot
    have hzero : asPrintedLightParticleSeries (1 / 10000) 1 1 (5 / 2) x = 0 :=
      tsum_eq_zero_of_not_summable hnot
    have hpos := lightParticleDensity_pos (lam := 1 / 10000) (mu := 1) (c := 1) (alpha := 5 / 2)
      (by norm_num) one_pos one_pos (by norm_num) hnonint hx
    rw [lightParticleDensity_eq_hypergeometric1F2Series (by norm_num) one_pos one_pos
      (by norm_num) hnonint hx] at hpos
    linarith
  let C : ℝ := (1 / 10000 : ℝ) * (1 : ℝ) ^ (5 / 2 : ℝ) /
    (4 * Real.pi * (1 : ℝ) ^ 2 * Real.Gamma (5 / 2))
  have hC_pos : 0 < C := by
    have hga : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    dsimp only [C]; positivity
  have hD_sum : Summable (counterexampleDiffTerm x) := hsumm_true.sub hsumm_print
  have hD_zero : ∑' k : ℕ, counterexampleDiffTerm x k = 0 := by
    dsimp only [counterexampleDiffTerm]
    rw [hsumm_true.tsum_sub hsumm_print]
    exact sub_eq_zero.mpr heq.symm
  have hD0_eq : counterexampleDiffTerm x 0 = -∑' k : ℕ, counterexampleDiffTerm x (k + 1) := by
    rw [← hD_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one] at hD_zero
    linarith
  let w : ℝ := ((1 / 10000 : ℝ) + 1) ^ 2 * ‖x‖ ^ 2 / (4 * (1 : ℝ) ^ 2)
  have hw_val : w = ((10001 / 10000 : ℝ) ^ 2 * (1 / 10 : ℝ) ^ 2) / 4 := by
    dsimp only [w]; rw [hx_norm]; norm_num
  have hw0 : 0 ≤ w := by rw [hw_val]; positivity
  have hw_small : 32 * w ≤ 1 / 8 := by rw [hw_val]; norm_num
  have hw_small16 : 16 * w ≤ 1 / 16 := by rw [hw_val]; norm_num
  have hD_formula : ∀ k : ℕ, counterexampleDiffTerm x k =
      C * ((1 / 10000 : ℝ) ^ k / k.factorial) * (
        2 * ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - (k : ℝ)) * Real.Gamma (5 / 2 + (k : ℝ) - 1) *
          generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
            (-((5 / 2 + (k : ℝ) - 2) / 2)) (-((5 / 2 + (k : ℝ) - 3) / 2)) w -
        2 ^ (2 - 5 / 2 - (k : ℝ)) * ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - (k : ℝ)) *
          Real.Gamma (5 / 2 + (k : ℝ) - 1) *
          generalizedHypergeometric1F2 (-(((k : ℝ) - 1) / 2))
            (-((5 / 2 + (k : ℝ) - 3) / 2)) (-((2 * (5 / 2) + (k : ℝ) + 1) / 4)) w) := by
    intro k
    dsimp only [counterexampleDiffTerm, lightParticleSeriesTerm, asPrintedLightParticleSeriesTerm,
      C, w]
    ring
  have hD0_lb : C * (7 / 80) ≤ counterexampleDiffTerm x 0 := by
    rw [hD_formula 0]
    have hf0 : ((0 : ℕ).factorial : ℝ) = (1 : ℝ) := by norm_num
    simp only [pow_zero, hf0, div_one, mul_one, Nat.cast_zero, zero_sub, sub_zero, add_zero]
    have hF1 : 9 / 10 ≤ generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
        (-((5 / 2 - 2) / 2)) (-((5 / 2 - 3) / 2)) w := by
      refine (one_sub_one_tenth_le_1F2_zero hw0 hw_small16
        (fun j ↦ by
          have : -((-1 : ℝ) / 2) + (j : ℝ) = (j : ℝ) + 1 / 2 := by ring
          rw [this, abs_of_pos (by positivity)]; linarith)
        (fun j _ ↦ by
          have heq : -((5 / 2 - 2 : ℝ) / 2) + (j : ℝ) = ((4 * (j : ℤ) - 1 : ℤ) : ℝ) / 4 := by
            push_cast; ring
          rw [heq]; exact quarter_le_abs_div_four _ (by omega))
        (fun j _ ↦ by
          have heq : -((5 / 2 - 3 : ℝ) / 2) + (j : ℝ) = ((4 * (j : ℤ) + 1 : ℤ) : ℝ) / 4 := by
            push_cast; ring
          rw [heq]; exact quarter_le_abs_div_four _ (by omega))).1
    have hF2 : generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
        (-((5 / 2 - 3) / 2)) (-((2 * (5 / 2) + 1) / 4)) w ≤ 11 / 10 := by
      refine (one_sub_one_tenth_le_1F2_zero hw0 hw_small16
        (fun j ↦ by
          have : -((-1 : ℝ) / 2) + (j : ℝ) = (j : ℝ) + 1 / 2 := by ring
          rw [this, abs_of_pos (by positivity)]; linarith)
        (fun j _ ↦ by
          have heq : -((5 / 2 - 3 : ℝ) / 2) + (j : ℝ) = ((4 * (j : ℤ) + 1 : ℤ) : ℝ) / 4 := by
            push_cast; ring
          rw [heq]; exact quarter_le_abs_div_four _ (by omega))
        (fun j hj ↦ by
          have heq : -((2 * (5 / 2) + 1 : ℝ) / 4) + (j : ℝ) =
              ((4 * (j : ℤ) - 6 : ℤ) : ℝ) / 4 := by push_cast; ring
          rw [heq] at hj ⊢
          exact quarter_le_abs_div_four _ fun h0 ↦ hj (by simp [h0]))).2
    have h2pow : (2 : ℝ) ^ (2 - (5 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h2pos : 0 ≤ (2 : ℝ) ^ (2 - (5 / 2 : ℝ)) := by positivity
    have hF2_nn : 0 ≤ generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
        (-((5 / 2 - 3) / 2)) (-((2 * (5 / 2) + 1) / 4)) w := by
      have h0 := (one_sub_one_tenth_le_1F2_zero hw0 hw_small16
        (fun j ↦ by
          have : -((-1 : ℝ) / 2) + (j : ℝ) = (j : ℝ) + 1 / 2 := by ring
          rw [this, abs_of_pos (by positivity)]; linarith)
        (fun j _ ↦ by
          have heq : -((5 / 2 - 3 : ℝ) / 2) + (j : ℝ) = ((4 * (j : ℤ) + 1 : ℤ) : ℝ) / 4 := by
            push_cast; ring
          rw [heq]; exact quarter_le_abs_div_four _ (by omega))
        (fun j hj ↦ by
          have heq : -((2 * (5 / 2) + 1 : ℝ) / 4) + (j : ℝ) =
              ((4 * (j : ℤ) - 6 : ℤ) : ℝ) / 4 := by push_cast; ring
          rw [heq] at hj ⊢
          exact quarter_le_abs_div_four _ fun h0 ↦ hj (by simp [h0]))).1
      linarith
    have hbr : 7 / 80 ≤
        2 * ((1 / 10000 : ℝ) + 1) ^ ((1 : ℝ) - 5 / 2) * Real.Gamma (5 / 2 - 1) *
          generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
            (-((5 / 2 - 2) / 2)) (-((5 / 2 - 3) / 2)) w -
        2 ^ ((2 : ℝ) - 5 / 2) * ((1 / 10000 : ℝ) + 1) ^ ((1 : ℝ) - 5 / 2) * Real.Gamma (5 / 2 - 1) *
          generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
            (-((5 / 2 - 3) / 2)) (-((2 * (5 / 2) + 1) / 4)) w := by
      have hga32 : 1 / 2 ≤ Real.Gamma (5 / 2 - 1) := by
        have h1 : Real.Gamma (5 / 2 - 1) = (1 / 2) * Real.sqrt Real.pi := by
          rw [show (5 / 2 : ℝ) - 1 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]
        have hpi : 1 ≤ Real.sqrt Real.pi := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
        linarith
      have hbase_ge : 1 / 4 ≤ ((1 / 10000 : ℝ) + 1) ^ (1 - (5 / 2 : ℝ)) := by
        calc (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ := by norm_num
          _ = (2 : ℝ) ^ (-(2 : ℝ)) := (Real.rpow_neg (by norm_num) 2).symm
          _ ≤ (2 : ℝ) ^ (1 - (5 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ ((1 / 10000 : ℝ) + 1) ^ (1 - (5 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
      have hfac_ge :
          1 / 8 ≤ ((1 / 10000 : ℝ) + 1) ^ ((1 : ℝ) - 5 / 2) * Real.Gamma (5 / 2 - 1) := by
        nlinarith
      have hdiff_F : 7 / 10 ≤
          2 * generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
              (-((5 / 2 - 2) / 2)) (-((5 / 2 - 3) / 2)) w -
            2 ^ ((2 : ℝ) - 5 / 2) * generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
              (-((5 / 2 - 3) / 2)) (-((2 * (5 / 2) + 1) / 4)) w := by
        nlinarith
      have hfact_eq :
          2 * ((1 / 10000 : ℝ) + 1) ^ ((1 : ℝ) - 5 / 2) * Real.Gamma (5 / 2 - 1) *
            generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
              (-((5 / 2 - 2) / 2)) (-((5 / 2 - 3) / 2)) w -
          2 ^ ((2 : ℝ) - 5 / 2) * ((1 / 10000 : ℝ) + 1) ^ ((1 : ℝ) - 5 / 2) *
              Real.Gamma (5 / 2 - 1) *
            generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
              (-((5 / 2 - 3) / 2)) (-((2 * (5 / 2) + 1) / 4)) w =
          (((1 / 10000 : ℝ) + 1) ^ ((1 : ℝ) - 5 / 2) * Real.Gamma (5 / 2 - 1)) *
            (2 * generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
                (-((5 / 2 - 2) / 2)) (-((5 / 2 - 3) / 2)) w -
              2 ^ ((2 : ℝ) - 5 / 2) * generalizedHypergeometric1F2 (-((-1 : ℝ) / 2))
                (-((5 / 2 - 3) / 2)) (-((2 * (5 / 2) + 1) / 4)) w) := by ring
      rw [hfact_eq]
      nlinarith
    exact mul_le_mul_of_nonneg_left hbr hC_pos.le
  have hD_succ_le : ∀ k : ℕ, ‖counterexampleDiffTerm x (k + 1)‖ ≤
      C * 36 * (1 / 1000 : ℝ) ^ (k + 1) := by
    intro k
    rw [hD_formula (k + 1), Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hC_pos,
      abs_of_pos (by positivity : 0 < (1 / 10000 : ℝ) ^ (k + 1) / (k + 1).factorial)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1F2_a : |generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
        (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 2) / 2)) (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2)) w| ≤
        2 * (2 : ℝ) ^ (k + 1) := by
      refine norm_1F2_le_of_quarter_denom hw0 hw_small
        (fun j ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        rw [abs_le]; constructor <;> push_cast <;> linarith
      · have heq : -((5 / 2 + ((k + 1 : ℕ) : ℝ) - 2) / 2) + (j : ℝ) =
            ((4 * (j : ℤ) - 2 * (k : ℤ) - 3 : ℤ) : ℝ) / 4 := by push_cast; ring
        rw [heq]; exact quarter_le_abs_div_four _ (by omega)
      · have heq : -((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2) + (j : ℝ) =
            ((4 * (j : ℤ) - 2 * (k : ℤ) - 1 : ℤ) : ℝ) / 4 := by push_cast; ring
        rw [heq]; exact quarter_le_abs_div_four _ (by omega)
    have h1F2_b : |generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
        (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2))
        (-((2 * (5 / 2) + ((k + 1 : ℕ) : ℝ) + 1) / 4)) w| ≤ 2 * (2 : ℝ) ^ (k + 1) := by
      refine norm_1F2_le_of_quarter_denom hw0 hw_small
        (fun j ↦ ?_) (fun j _ ↦ ?_) (fun j hj ↦ ?_)
      · have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        rw [abs_le]; constructor <;> push_cast <;> linarith
      · have heq : -((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2) + (j : ℝ) =
            ((4 * (j : ℤ) - 2 * (k : ℤ) - 1 : ℤ) : ℝ) / 4 := by push_cast; ring
        rw [heq]; exact quarter_le_abs_div_four _ (by omega)
      · have heq : -((2 * (5 / 2) + ((k + 1 : ℕ) : ℝ) + 1) / 4) + (j : ℝ) =
            ((4 * (j : ℤ) - (k : ℤ) - 7 : ℤ) : ℝ) / 4 := by push_cast; ring
        rw [heq] at hj ⊢
        exact quarter_le_abs_div_four _ fun h0 ↦ hj (by simp [h0])
    have hbase_le : ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by push_cast; linarith)
    have h2_le : (2 : ℝ) ^ (2 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by push_cast; linarith)
    have hga_nn : 0 ≤ Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) :=
      (Real.Gamma_pos_of_pos (by push_cast; linarith)).le
    have hga_le : Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) ≤ ((k + 3).factorial : ℝ) :=
      gamma_five_halves_add_le (k + 1)
    have hbr_abs : |2 * ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
          Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
          generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
            (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 2) / 2)) (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2)) w -
        2 ^ (2 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
          ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
          Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
          generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
            (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2))
            (-((2 * (5 / 2) + ((k + 1 : ℕ) : ℝ) + 1) / 4)) w| ≤
        6 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) := by
      have ht1 : |2 * ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
            Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
            generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
              (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 2) / 2))
              (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2)) w| ≤
          4 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_pos (by positivity : 0 < ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ))),
          abs_of_nonneg hga_nn]
        calc 2 * ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
              Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
              |generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
                (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 2) / 2))
                (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2)) w|
            ≤ 2 * 1 * ((k + 3).factorial : ℝ) * (2 * (2 : ℝ) ^ (k + 1)) := by gcongr
          _ = 4 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) := by ring
      have ht2 : |2 ^ (2 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
            ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
            Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
            generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
              (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2))
              (-((2 * (5 / 2) + ((k + 1 : ℕ) : ℝ) + 1) / 4)) w| ≤
          2 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) := by
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (2 - 5 / 2 - ((k + 1 : ℕ) : ℝ))),
          abs_of_pos (by positivity : 0 < ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ))),
          abs_of_nonneg hga_nn]
        calc (2 : ℝ) ^ (2 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
              ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
              Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
              |generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
                (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2))
                (-((2 * (5 / 2) + ((k + 1 : ℕ) : ℝ) + 1) / 4)) w|
            ≤ 1 * 1 * ((k + 3).factorial : ℝ) * (2 * (2 : ℝ) ^ (k + 1)) := by gcongr
          _ = 2 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) := by ring
      calc _ ≤ _ + _ := abs_sub _ _
        _ ≤ 4 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) +
              2 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) := add_le_add ht1 ht2
        _ = 6 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1) := by ring
    have hfact_ratio : ((k + 3).factorial : ℝ) / (k + 1).factorial ≤ 6 * (5 : ℝ) ^ (k + 1) := by
      have hfac3 : ((k + 3).factorial : ℝ) =
          ((k : ℝ) + 3) * (((k : ℝ) + 2) * ((k + 1).factorial : ℝ)) := by
        rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_mul]
        push_cast; ring
      have hf1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      have hpow5 : ∀ m : ℕ, ((m : ℝ) + 2) * ((m : ℝ) + 3) ≤ 6 * (5 : ℝ) ^ (m + 1) := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ihm =>
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          rw [pow_succ']
          push_cast
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 5) (m + 1)]
      rw [hfac3]
      calc ((k : ℝ) + 3) * (((k : ℝ) + 2) * ((k + 1).factorial : ℝ)) / ((k + 1).factorial : ℝ)
          = ((k : ℝ) + 2) * ((k : ℝ) + 3) := by field_simp [hf1]
        _ ≤ 6 * (5 : ℝ) ^ (k + 1) := hpow5 k
    calc C * ((1 / 10000 : ℝ) ^ (k + 1) / (k + 1).factorial) *
          |2 * ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
            Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
            generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
              (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 2) / 2))
              (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2)) w -
          2 ^ (2 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
            ((1 / 10000 : ℝ) + 1) ^ (1 - 5 / 2 - ((k + 1 : ℕ) : ℝ)) *
            Real.Gamma (5 / 2 + ((k + 1 : ℕ) : ℝ) - 1) *
            generalizedHypergeometric1F2 (-((((k + 1 : ℕ) : ℝ) - 1) / 2))
              (-((5 / 2 + ((k + 1 : ℕ) : ℝ) - 3) / 2))
              (-((2 * (5 / 2) + ((k + 1 : ℕ) : ℝ) + 1) / 4)) w|
        ≤ C * ((1 / 10000 : ℝ) ^ (k + 1) / (k + 1).factorial) *
            (6 * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 1)) := by gcongr
      _ = C * 6 * (((k + 3).factorial : ℝ) / (k + 1).factorial) *
            ((1 / 10000 : ℝ) * 2) ^ (k + 1) := by rw [mul_pow]; ring
      _ ≤ C * 6 * (6 * (5 : ℝ) ^ (k + 1)) * ((1 / 10000 : ℝ) * 2) ^ (k + 1) := by gcongr
      _ = C * 36 * ((5 : ℝ) ^ (k + 1) * ((1 / 10000 : ℝ) * 2) ^ (k + 1)) := by ring
      _ = C * 36 * (5 * ((1 / 10000 : ℝ) * 2)) ^ (k + 1) := by rw [← mul_pow]
      _ = C * 36 * (1 / 1000 : ℝ) ^ (k + 1) := by norm_num
  have hgeom : Summable fun k : ℕ ↦ C * 36 * (1 / 1000 : ℝ) ^ (k + 1) := by
    have hs := (summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 1000 : ℝ) < 1)).mul_left (C * 36 * (1 / 1000))
    simpa [pow_succ', mul_assoc] using hs
  have htail_le : |∑' k : ℕ, counterexampleDiffTerm x (k + 1)| ≤ C * (36 / 999) := by
    have hD_shift : Summable fun k : ℕ ↦ counterexampleDiffTerm x (k + 1) :=
      (summable_nat_add_iff 1).mpr hD_sum
    have hDnorm_shift : Summable fun k : ℕ ↦ ‖counterexampleDiffTerm x (k + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD_succ_le hgeom
    rw [← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, counterexampleDiffTerm x (k + 1)‖
        ≤ ∑' k : ℕ, ‖counterexampleDiffTerm x (k + 1)‖ :=
          norm_tsum_le_tsum_norm hDnorm_shift
      _ ≤ ∑' k : ℕ, C * 36 * (1 / 1000 : ℝ) ^ (k + 1) :=
          hDnorm_shift.tsum_le_tsum hD_succ_le hgeom
      _ = C * 36 * (1 / 1000) * (1 - (1 / 1000 : ℝ))⁻¹ := by
          simp_rw [pow_succ', ← mul_assoc]
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = C * (36 / 999) := by ring
  have habs := abs_le.mp htail_le
  nlinarith

end Papers.arxiv_2511_08116

