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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2511_08116.RandomFlight

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Heavy-Particle Surface Soil Pollution Model and Macdonald Bessel Series

Formalization of Section 4 of Alexander D. Kolesnik,
*A diffusion model of surface soil pollution based on planar finite-velocity stochastic motion
with random lifetime* (`arXiv:2511.08116`):

1. **Exponential lifetime distribution** (`heavyLifetimeDensity`): the `μ`-exponential lifetime
   density `q(t) = μ exp (-μ t)` for `t ≥ 0` and `0` for `t < 0`, identified with
   `ProbabilityTheory.exponentialPDFReal μ`.
2. **Heavy-particle stationary pollution density** (`heavyParticleDensity`): the integral
   representation `p_h(x)` specialized from `generalPollutionDensity`.
3. **Laplace–Macdonald power-radical integral** (`integral_exp_neg_mul_rpow_sub_sq`): the
   Prudnikov–Brychkov–Marichev identity evaluating
   `∫ τ in Ioi a, exp (-β τ) * (τ² - a²)^((k - 1)/2)` as
   `π^(-1/2) Γ((k + 1)/2) (2a/β)^(k/2) K_{k/2}(β a)` for `k ∈ ℕ`, `0 < a`, and `0 < β`.
4. **Theorem 1 (`heavyParticleDensity_eq_besselKSeries`)**: expansion of `p_h(x)` into the
   convergent series of Macdonald functions `K_{k/2}((λ + μ) ‖x‖ / c)` for all `x ≠ 0`, together
   with positivity and radial monotonicity away from the source.

## Main declarations

* `Papers.arxiv_2511_08116.heavyLifetimeDensity`,
  `Papers.arxiv_2511_08116.heavyLifetimeDensity_eq_exponentialPDFReal`:
  `μ`-exponential lifetime density.
* `Papers.arxiv_2511_08116.heavyParticleDensity`,
  `Papers.arxiv_2511_08116.heavyParticleDensity_eq_generalPollutionDensity`:
  heavy-particle stationary density integral.
* `Papers.arxiv_2511_08116.integral_exp_neg_mul_rpow_sub_sq`:
  Laplace transform of `(τ² - a²)^((k - 1)/2)` on `(a, ∞)` in terms of `Real.besselK`.
* `Papers.arxiv_2511_08116.heavyParticleSeriesTerm`,
  `Papers.arxiv_2511_08116.heavyParticleSeries`,
  `Papers.arxiv_2511_08116.heavyParticleDensity_eq_besselKSeries`,
  `Papers.arxiv_2511_08116.heavyParticleDensity_pos`,
  `Papers.arxiv_2511_08116.heavyParticleDensity_anti_norm`:
  Theorem 1 Macdonald Bessel series representation, positivity, and radial decay.

## Source correspondence

* `RandomLifetime.tex`:
  - `\label{LifetimeDensity1}`: `heavyLifetimeDensity`,
    `heavyLifetimeDensity_eq_exponentialPDFReal`.
  - `\label{PollutionDensity1}`: `heavyParticleDensity`,
    `heavyParticleDensity_eq_generalPollutionDensity`.
  - `\cite[item 2.3.5, formula 4]{pbm2}`: `integral_exp_neg_mul_rpow_sub_sq`.
  - `Theorem 1`: `heavyParticleSeriesTerm`, `heavyParticleSeries`,
    `heavyParticleDensity_eq_besselKSeries`.

## Formalization Notes

None for Section 4 (a column header in Table 1 prints `p_l(x)` in place of `p_h(x)` while the
table caption states `p_h(x)`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real Nat

namespace Papers.arxiv_2511_08116

/-! ### Exponential lifetime density and heavy-particle pollution integral -/

/-- Exponential lifetime density `q(t) = μ exp (-μ t)` for `t ≥ 0` and `0` for `t < 0`
in the heavy-particle model. -/
def heavyLifetimeDensity (mu t : ℝ) : ℝ :=
  if 0 ≤ t then mu * Real.exp (-mu * t) else 0

/-- Unfolding formula for `heavyLifetimeDensity`. -/
theorem heavyLifetimeDensity_def (mu t : ℝ) :
    heavyLifetimeDensity mu t = if 0 ≤ t then mu * Real.exp (-mu * t) else 0 := rfl

/-- Identification of `heavyLifetimeDensity` with `ProbabilityTheory.exponentialPDFReal`. -/
theorem heavyLifetimeDensity_eq_exponentialPDFReal (mu t : ℝ) :
    heavyLifetimeDensity mu t = ProbabilityTheory.exponentialPDFReal mu t := by
  rw [heavyLifetimeDensity_def, ProbabilityTheory.exponentialPDFReal,
    ProbabilityTheory.gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, neg_mul]

/-- Stationary surface soil pollution density `p_h(x)` in the heavy-particle model with
speed `c`, direction-change rate `λ`, and exponential lifetime rate `μ`. -/
def heavyParticleDensity (lam mu c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam * mu / (2 * Real.pi * c)) *
    ∫ tau in Ioi (‖x‖ / c),
      Real.exp (-(lam + mu) * tau) *
        (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))

/-- Unfolding formula for `heavyParticleDensity`. -/
theorem heavyParticleDensity_def (lam mu c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    heavyParticleDensity lam mu c x =
      (lam * mu / (2 * Real.pi * c)) *
        ∫ tau in Ioi (‖x‖ / c),
          Real.exp (-(lam + mu) * tau) *
            (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
              Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) := rfl

/-- Radial symmetry of the heavy-particle stationary pollution density `p_h(x)`. -/
theorem heavyParticleDensity_radial (lam mu c : ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : ‖x‖ = ‖y‖) :
    heavyParticleDensity lam mu c x = heavyParticleDensity lam mu c y := by
  simp only [heavyParticleDensity_def, hxy]

/-- Specialization of `generalPollutionDensity` to `heavyLifetimeDensity mu` equals
`heavyParticleDensity` whenever `0 ≤ c`. -/
theorem heavyParticleDensity_eq_generalPollutionDensity (lam mu : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin 2)) :
    heavyParticleDensity lam mu c x =
      generalPollutionDensity lam c (heavyLifetimeDensity mu) x := by
  rw [heavyParticleDensity_def, generalPollutionDensity_def, ← integral_const_mul]
  have hcongr : (∫ tau in Ioi (‖x‖ / c),
      Real.exp (-lam * tau) *
        (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) *
        heavyLifetimeDensity mu tau) =
      ∫ tau in Ioi (‖x‖ / c),
        mu * (Real.exp (-(lam + mu) * tau) *
          (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun tau (htau : ‖x‖ / c < tau) ↦ ?_
    have htau_nonneg : 0 ≤ tau := le_trans (div_nonneg (norm_nonneg x) hc) htau.le
    simp only [heavyLifetimeDensity_def, htau_nonneg, ↓reduceIte,
      show -(lam + mu) * tau = -lam * tau + -mu * tau by ring, Real.exp_add]
    ring
  rw [hcongr, integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun tau _ ↦ ?_
  ring

/-! ### Laplace–Macdonald power-radical integral on `(a, ∞)` -/

private noncomputable def unitBesselRadIntegral (k : ℕ) (z : ℝ) : ℝ :=
  ∫ u in Ioi (1 : ℝ), Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)

private noncomputable def unitBesselRadClosed (k : ℕ) (z : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * Real.Gamma (((k : ℝ) + 1) / 2) *
    (2 / z) ^ ((k : ℝ) / 2) * Real.besselK ((k : ℝ) / 2) z

private lemma rpow_sq_sub_one_le (m : ℕ) {u : ℝ} (hu : 2 < u) :
    (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2) ≤ u ^ (m : ℝ) := by
  have hu_pos : 0 < u := by linarith
  have hu2_pos : 0 < u ^ 2 - 1 := by nlinarith
  have hu2_le : u ^ 2 - 1 ≤ u ^ 2 := by linarith
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_sub, Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
  · have hexp_nonneg : 0 ≤ ((m : ℝ) - 1) / 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      linarith
    calc (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2)
        ≤ (u ^ 2) ^ (((m : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow hu2_pos.le hu2_le hexp_nonneg
      _ = u ^ ((m : ℝ) - 1) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
          congr 1; ring
      _ ≤ u ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

private lemma integrableOn_unitBesselRad (k : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2))
      (Ioi (1 : ℝ)) := by
  have hsplit : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have heq : EqOn (fun u : ℝ ↦ Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2))
        (fun u : ℝ ↦ Real.exp (-z * u) * (u + 1) ^ (((k : ℝ) - 1) / 2) *
          (u - 1) ^ (((k : ℝ) - 1) / 2)) (Ioc 1 2) := by
      intro u hu
      dsimp only
      have hu1 : 0 < u - 1 := sub_pos.mpr hu.1
      have hu2 : 0 < u + 1 := by linarith [hu.1]
      have hsub : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
      rw [hsub, Real.mul_rpow hu1.le hu2.le]
      ring
    have hpow_int : IntervalIntegrable (fun u : ℝ ↦ (u - 1) ^ (((k : ℝ) - 1) / 2)) volume 1 2 := by
      have hexp : (-1 : ℝ) < ((k : ℝ) - 1) / 2 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      convert (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp).comp_sub_right 1
        using 1 <;> norm_num
    have hcont : ContinuousOn
        (fun u : ℝ ↦ Real.exp (-z * u) * (u + 1) ^ (((k : ℝ) - 1) / 2)) (uIcc 1 2) := by
      refine (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-z * u)).continuousOn.mul ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      linarith [hu.1]
    have hprod : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-z * u) * (u + 1) ^ (((k : ℝ) - 1) / 2) *
          (u - 1) ^ (((k : ℝ) - 1) / 2)) (Ioc 1 2) :=
      (hpow_int.continuousOn_mul hcont).1
    exact hprod.congr_fun heq.symm measurableSet_Ioc
  · have hk0 : (-1 : ℝ) < (k : ℝ) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hgamma : IntegrableOn (fun u : ℝ ↦ u ^ (k : ℝ) * Real.exp (-z * u)) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := z)
        hk0 one_pos hz
      exact h.congr_fun (fun u _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi
    refine (hgamma.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
    have hu2_pos : 0 < u ^ 2 - 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu2_pos _))]
    calc Real.exp (-z * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)
        ≤ Real.exp (-z * u) * u ^ (k : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_sq_sub_one_le k hu) (Real.exp_pos _).le
      _ = u ^ (k : ℝ) * Real.exp (-z * u) := mul_comm _ _

private lemma unitBesselRad_zero (z : ℝ) :
    unitBesselRadIntegral 0 z = unitBesselRadClosed 0 z := by
  have hrhs : unitBesselRadClosed 0 z = Real.besselK 0 z := by
    dsimp only [unitBesselRadClosed]
    simp only [Nat.cast_zero, zero_add, zero_div, Real.rpow_zero, mul_one,
      Real.Gamma_one_half_eq]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [hrhs, unitBesselRadIntegral, Real.besselK_def]
  have himg : Real.cosh '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.one_lt_cosh.mpr ht.ne'
    · intro hu
      refine ⟨Real.arcosh u, Real.arcosh_pos hu, Real.cosh_arcosh hu.le⟩
  have hinj : InjOn Real.cosh (Ioi 0) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    rw [← Real.arcosh_cosh ht₁.le, ← Real.arcosh_cosh ht₂.le, h]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hcosh2 : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  simp only [Nat.cast_zero, zero_sub, zero_mul, Real.cosh_zero, mul_one, smul_eq_mul,
    abs_of_pos hsinh]
  rw [hcosh2, ← Real.rpow_natCast (Real.sinh t) 2, ← Real.rpow_mul hsinh.le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp [hsinh.ne']

private lemma unitBesselRad_one {z : ℝ} (hz : 0 < z) :
    unitBesselRadIntegral 1 z = unitBesselRadClosed 1 z := by
  have hlhs : unitBesselRadIntegral 1 z = Real.exp (-z) / z := by
    dsimp only [unitBesselRadIntegral]
    simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    let g : ℝ → ℝ := fun u ↦ -(Real.exp (-z * u) / z)
    have htop : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-z * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))
      simpa [g] using (h1.div_const z).neg
    have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt g (Real.exp (-z * u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -z * s) (-z) u :=
        ((hasDerivAt_id u).const_mul (-z)).congr_deriv (by ring)
      exact ((h1.exp.div_const z).neg).congr_deriv (by field_simp [hz.ne'])
    simpa [g] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (by simpa [Nat.cast_one] using integrableOn_unitBesselRad 1 hz) htop
  rw [hlhs]
  dsimp only [unitBesselRadClosed]
  simp only [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one]
  rw [Real.besselK_one_half hz, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two,
    Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hz_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hpi, hz_ne, h2_ne]
  rw [Real.sq_sqrt hz.le]

private lemma integrableOn_mul_unitBesselRad (m : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2))
      (Ioi (1 : ℝ)) := by
  have hsplit : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_unitBesselRad m hz).mono_set Ioc_subset_Ioi_self |>.const_mul 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith [hu.1]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [hu.2,
      show 0 < Real.exp (-z * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2) by positivity]
  · have hm0 : (-1 : ℝ) < (m : ℝ) + 1 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hgamma : IntegrableOn (fun u : ℝ ↦ u ^ ((m : ℝ) + 1) * Real.exp (-z * u)) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ) + 1) (b := z)
        hm0 one_pos hz
      exact h.congr_fun (fun u _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi
    refine (hgamma.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
    have hu_pos : 0 < u := by linarith
    have hu2_pos : 0 < u ^ 2 - 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have humul : u * u ^ (m : ℝ) = u ^ ((m : ℝ) + 1) := by
      calc u * u ^ (m : ℝ)
          = u ^ (1 : ℝ) * u ^ (m : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((1 : ℝ) + (m : ℝ)) := (Real.rpow_add hu_pos _ _).symm
        _ = u ^ ((m : ℝ) + 1) := by ring_nf
    calc u * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2)
        ≤ u * Real.exp (-z * u) * u ^ (m : ℝ) := by
          gcongr
          exact rpow_sq_sub_one_le m hu
      _ = (u * u ^ (m : ℝ)) * Real.exp (-z * u) := by ring
      _ = u ^ ((m : ℝ) + 1) * Real.exp (-z * u) := by rw [humul]

private lemma hasDerivAt_unitBesselRad (m : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (unitBesselRadIntegral m)
      (-∫ u in Ioi (1 : ℝ), u * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2)) z := by
  have hz2 : 0 < z / 2 := half_pos hz
  let F : ℝ → ℝ → ℝ := fun y u ↦ Real.exp (-y * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2)
  let F' : ℝ → ℝ → ℝ := fun y u ↦ -(u * Real.exp (-y * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2))
  let bound : ℝ → ℝ := fun u ↦ u * Real.exp (-(z / 2) * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1 : ℝ))) (s := Ioi (z / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hz))
    (Eventually.of_forall fun y ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrableOn_unitBesselRad m hz)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (?_)
    (integrableOn_mul_unitBesselRad m hz2)
    (?_)).2
  · refine hd.congr_deriv ?_
    dsimp only [F']
    rw [integral_neg]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u) y (hy : z / 2 < y)
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hexp : Real.exp (-y * u) ≤ Real.exp (-(z / 2) * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ y _
    dsimp only [F, F']
    have h1 : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) y :=
      ((hasDerivAt_id y).neg.mul_const u).congr_deriv (by ring)
    exact ((h1.exp).mul_const _).congr_deriv (by ring)

private lemma unitBesselRad_step (m : ℕ) {z : ℝ} (hz : 0 < z) :
    unitBesselRadIntegral (m + 2) z =
      ((m + 1 : ℝ) / z) *
        ∫ u in Ioi (1 : ℝ), u * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2) := by
  let g : ℝ → ℝ := fun u ↦ -(Real.exp (-z * u) / z) * (u ^ 2 - 1) ^ (((m : ℝ) + 1) / 2)
  let g' : ℝ → ℝ := fun u ↦
    Real.exp (-z * u) * (u ^ 2 - 1) ^ ((((m + 2 : ℕ) : ℝ) - 1) / 2) -
      ((m + 1 : ℝ) / z) * (u * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2))
  have hm1_pos : 0 < ((m : ℝ) + 1) / 2 := by positivity
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt g (g' u) u := by
    intro u (hu : 1 < u)
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    have h1 : HasDerivAt (fun s : ℝ ↦ -(Real.exp (-z * s) / z)) (Real.exp (-z * u)) u := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -z * s) (-z) u :=
        ((hasDerivAt_id u).const_mul (-z)).congr_deriv (by ring)
      exact ((hlin.exp.div_const z).neg).congr_deriv (by field_simp [hz.ne'])
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * u) u := by
      have hs : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * u ^ (2 - 1) * 1) u :=
        (hasDerivAt_id' u).pow 2
      simpa using (hs.sub_const 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ (((m : ℝ) + 1) / 2))
        ((((m : ℝ) + 1) / 2) * (u ^ 2 - 1) ^ ((((m : ℝ) + 1) / 2) - 1) * (2 * u)) u :=
      (hsq.rpow_const (Or.inl hu2.ne')).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    have hexp1 : ((((m + 2 : ℕ) : ℝ) - 1) / 2) = ((m : ℝ) + 1) / 2 := by push_cast; ring
    have hexp2 : (((m : ℝ) + 1) / 2) - 1 = ((m : ℝ) - 1) / 2 := by ring
    rw [hexp1, hexp2]
    field_simp [hz.ne']
    ring
  have hcont : ContinuousWithinAt g (Ici 1) 1 := by
    refine ContinuousAt.continuousWithinAt ?_
    dsimp only [g]
    refine ContinuousAt.mul (by fun_prop) ?_
    exact (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hm1_pos.le).continuousAt
  have hg'_int : IntegrableOn g' (Ioi 1) :=
    (integrableOn_unitBesselRad (m + 2) hz).sub
      ((integrableOn_mul_unitBesselRad m hz).const_mul ((m + 1 : ℝ) / z))
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun u : ℝ ↦ (1 / z ^ (m + 2)) * ((z * u) ^ (m + 1) * Real.exp (-(z * u))))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ (z * u) ^ (m + 1) * Real.exp (-(z * u))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
          (tendsto_id.const_mul_atTop hz)
      simpa using h0.const_mul (1 / z ^ (m + 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u (hu : 1 < u)
    have hu_pos : 0 < u := by linarith
    have hu2_pos : 0 < u ^ 2 - 1 := by nlinarith
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (div_pos (Real.exp_pos _) hz),
      abs_of_pos (Real.rpow_pos_of_pos hu2_pos _)]
    have hrpow : (u ^ 2 - 1) ^ (((m : ℝ) + 1) / 2) ≤ (u : ℝ) ^ (m + 1) := by
      calc (u ^ 2 - 1) ^ (((m : ℝ) + 1) / 2)
          ≤ (u ^ 2) ^ (((m : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow hu2_pos.le (by linarith) hm1_pos.le
        _ = u ^ ((2 : ℝ) * (((m : ℝ) + 1) / 2)) := by
            rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; push_cast; rfl
        _ = (u : ℝ) ^ (m + 1) := by
            rw [show (2 : ℝ) * (((m : ℝ) + 1) / 2) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
    calc Real.exp (-z * u) / z * (u ^ 2 - 1) ^ (((m : ℝ) + 1) / 2)
        ≤ Real.exp (-z * u) / z * (u : ℝ) ^ (m + 1) := by gcongr
      _ = 1 / z ^ (m + 2) * ((z * u) ^ (m + 1) * Real.exp (-(z * u))) := by
          rw [mul_pow, pow_succ]
          field_simp [hz.ne']
          ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hg'_int htop
  have hg1 : g 1 = 0 := by simp [g, Real.zero_rpow hm1_pos.ne']
  rw [hg1, sub_zero] at hftc
  dsimp only [g'] at hftc
  rw [integral_sub (integrableOn_unitBesselRad (m + 2) hz)
    ((integrableOn_mul_unitBesselRad m hz).const_mul ((m + 1 : ℝ) / z)),
    integral_const_mul] at hftc
  dsimp only [unitBesselRadIntegral]
  linarith

private lemma hasDerivAt_unitBesselRadClosed (m : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (unitBesselRadClosed m)
      (-(z / ((m : ℝ) + 1)) * unitBesselRadClosed (m + 2) z) z := by
  let ν : ℝ := (m : ℝ) / 2
  let C : ℝ := (1 / Real.sqrt Real.pi) * Real.Gamma (((m : ℝ) + 1) / 2) * (2 : ℝ) ^ ν
  have hev :
      unitBesselRadClosed m =ᶠ[𝓝 z] fun y : ℝ ↦ C * (y ^ (-ν) * Real.besselK ν y) := by
    filter_upwards [eventually_gt_nhds hz] with y (hy : 0 < y)
    dsimp only [unitBesselRadClosed, C, ν]
    have hdiv :
        (2 / y) ^ ((m : ℝ) / 2) = (2 : ℝ) ^ ((m : ℝ) / 2) * y ^ (-((m : ℝ) / 2)) := by
      rw [Real.div_rpow zero_le_two hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le]
    rw [hdiv]
    ring
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (-ν)) ((-ν) * z ^ (-ν - 1)) z := by
    convert (hasDerivAt_id' z).rpow_const (Or.inl hz.ne') using 1
    ring
  have hd_bessel :
      HasDerivAt (Real.besselK ν) (ν / z * Real.besselK ν z - Real.besselK (ν + 1) z) z := by
    refine (Real.hasDerivAt_besselK ν hz).congr_deriv ?_
    linear_combination (1 / 2 : ℝ) * Real.besselK_add_one_sub_besselK_sub_one ν hz
  have hd_prod : HasDerivAt (fun y : ℝ ↦ C * (y ^ (-ν) * Real.besselK ν y))
      (C * (((-ν) * z ^ (-ν - 1)) * Real.besselK ν z +
        z ^ (-ν) * (ν / z * Real.besselK ν z - Real.besselK (ν + 1) z))) z :=
    (hd_pow.mul hd_bessel).const_mul C
  refine (hd_prod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hzpow : z ^ (-ν - 1) * z = z ^ (-ν) := by
    rw [show -ν - 1 = -ν + (-1 : ℝ) by ring, Real.rpow_add hz, Real.rpow_neg_one,
      inv_mul_cancel_right₀ hz.ne']
  have hderiv_simp : C * (((-ν) * z ^ (-ν - 1)) * Real.besselK ν z +
      z ^ (-ν) * (ν / z * Real.besselK ν z - Real.besselK (ν + 1) z)) =
      -(C * z ^ (-ν) * Real.besselK (ν + 1) z) := by
    have hcancel : (-ν) * z ^ (-ν - 1) + z ^ (-ν) * (ν / z) = 0 := by
      calc (-ν) * z ^ (-ν - 1) + z ^ (-ν) * (ν / z)
          = (-ν) * z ^ (-ν - 1) + (z ^ (-ν - 1) * z) * (ν / z) := by rw [hzpow]
        _ = 0 := by field_simp [hz.ne']; ring
    linear_combination C * Real.besselK ν z * hcancel
  rw [hderiv_simp]
  dsimp only [unitBesselRadClosed, C, ν]
  have hgamma : Real.Gamma ((((m + 2 : ℕ) : ℝ) + 1) / 2) =
      (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
    rw [show (((m + 2 : ℕ) : ℝ) + 1) / 2 = (((m : ℝ) + 1) / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hpow2 : (2 / z) ^ (((m + 2 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ ((m : ℝ) / 2) * z ^ (-((m : ℝ) / 2)) *
      (2 / z) := by
    rw [show (((m + 2 : ℕ) : ℝ) / 2) = ((m : ℝ) / 2) + 1 by push_cast; ring,
      Real.rpow_add (by positivity), Real.rpow_one, Real.div_rpow zero_le_two hz.le,
      div_eq_mul_inv, ← Real.rpow_neg hz.le]
  have hord : (((m + 2 : ℕ) : ℝ) / 2) = (m : ℝ) / 2 + 1 := by push_cast; ring
  rw [hgamma, hpow2, hord]
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1_ne, hz.ne']

private lemma unitBesselRad_eq_closed (k : ℕ) {z : ℝ} (hz : 0 < z) :
    unitBesselRadIntegral k z = unitBesselRadClosed k z := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    rcases k with _ | _ | m
    · exact unitBesselRad_zero z
    · exact unitBesselRad_one hz
    · have hev : unitBesselRadIntegral m =ᶠ[𝓝 z] unitBesselRadClosed m := by
        filter_upwards [eventually_gt_nhds hz] with y hy using ih m (by omega) hy
      have hd1 := hasDerivAt_unitBesselRad m hz
      have hd2 := (hasDerivAt_unitBesselRadClosed m hz).congr_of_eventuallyEq hev
      have hderiv_eq := hd1.unique hd2
      rw [unitBesselRad_step m hz]
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmul : ((m + 1 : ℝ) / z) *
          (-∫ u in Ioi (1 : ℝ), u * Real.exp (-z * u) * (u ^ 2 - 1) ^ (((m : ℝ) - 1) / 2)) =
          ((m + 1 : ℝ) / z) * (-(z / ((m : ℝ) + 1)) * unitBesselRadClosed (m + 2) z) :=
        congrArg (((m + 1 : ℝ) / z) * ·) hderiv_eq
      field_simp [hm1_ne, hz.ne'] at hmul ⊢
      linarith

/-- Prudnikov–Brychkov–Marichev Laplace transform identity (Vol. 1, item 2.3.5, formula 4):
for every `k : ℕ`, `0 < a`, and `0 < β`,
`∫ τ in Ioi a, exp (-β τ) * (τ² - a²)^((k - 1)/2)` equals
`π^(-1/2) Γ((k + 1)/2) (2a/β)^(k/2) K_{k/2}(β a)`. -/
theorem integral_exp_neg_mul_rpow_sub_sq (k : ℕ) {a beta : ℝ} (ha : 0 < a) (hbeta : 0 < beta) :
    (∫ tau in Ioi a, Real.exp (-beta * tau) * (tau ^ 2 - a ^ 2) ^ (((k : ℝ) - 1) / 2)) =
      (1 / Real.sqrt Real.pi) * Real.Gamma (((k : ℝ) + 1) / 2) *
        (2 * a / beta) ^ ((k : ℝ) / 2) * Real.besselK ((k : ℝ) / 2) (beta * a) := by
  have hz : 0 < beta * a := mul_pos hbeta ha
  have himg : (fun u : ℝ ↦ a * u) '' Ioi (1 : ℝ) = Ioi a := by
    ext tau
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      nlinarith
    · intro htau
      refine ⟨tau / a, (one_lt_div ha).mpr htau, mul_div_cancel₀ tau ha.ne'⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h)]
  have hcongr : (∫ u in Ioi (1 : ℝ),
      |a * 1| • (Real.exp (-beta * (a * u)) * ((a * u) ^ 2 - a ^ 2) ^ (((k : ℝ) - 1) / 2))) =
      a ^ (k : ℝ) * unitBesselRadIntegral k (beta * a) := by
    dsimp only [unitBesselRadIntegral]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    have hfactor : (a * u) ^ 2 - a ^ 2 = a ^ 2 * (u ^ 2 - 1) := by ring
    have hexp2 : (a ^ 2) ^ (((k : ℝ) - 1) / 2) = a ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
      congr 1; ring
    have hapow : a * a ^ ((k : ℝ) - 1) = a ^ (k : ℝ) := by
      calc a * a ^ ((k : ℝ) - 1)
          = a ^ (1 : ℝ) * a ^ ((k : ℝ) - 1) := by rw [Real.rpow_one]
        _ = a ^ ((1 : ℝ) + ((k : ℝ) - 1)) := (Real.rpow_add ha _ _).symm
        _ = a ^ (k : ℝ) := by ring_nf
    rw [mul_one, abs_of_pos ha, smul_eq_mul, hfactor, Real.mul_rpow (sq_nonneg a) hu2.le, hexp2]
    calc a * (Real.exp (-beta * (a * u)) * (a ^ ((k : ℝ) - 1) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)))
        = (a * a ^ ((k : ℝ) - 1)) * (Real.exp (-(beta * a) * u) *
            (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by ring_nf
      _ = a ^ (k : ℝ) * (Real.exp (-(beta * a) * u) *
            (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by rw [hapow]
  rw [hcongr, unitBesselRad_eq_closed k hz]
  dsimp only [unitBesselRadClosed]
  have h2ab : (2 * a / beta) ^ ((k : ℝ) / 2) = a ^ (k : ℝ) * (2 / (beta * a)) ^ ((k : ℝ) / 2) := by
    have hquot : 2 * a / beta = a ^ (2 : ℝ) * (2 / (beta * a)) := by
      rw [Real.rpow_two]; field_simp [ha.ne', hbeta.ne']
    rw [hquot, Real.mul_rpow (Real.rpow_nonneg ha.le 2) (by positivity), ← Real.rpow_mul ha.le,
      show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring]
  rw [h2ab]
  ring

/-! ### Theorem 1: Macdonald Bessel series representation of `p_h(x)` -/

/-- The `k`-th series term in the Macdonald Bessel expansion of the heavy-particle stationary
density `p_h(x)`. -/
def heavyParticleSeriesTerm (lam mu c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  (lam * mu / (2 * Real.pi ^ (3 / 2 : ℝ) * c ^ 2)) * (lam ^ k / k.factorial) *
    Real.Gamma (((k : ℝ) + 1) / 2) *
    (2 * ‖x‖ / (c * (lam + mu))) ^ ((k : ℝ) / 2) *
    Real.besselK ((k : ℝ) / 2) ((lam + mu) * ‖x‖ / c)

/-- Unfolding formula for `heavyParticleSeriesTerm`. -/
theorem heavyParticleSeriesTerm_def (lam mu c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    heavyParticleSeriesTerm lam mu c x k =
      (lam * mu / (2 * Real.pi ^ (3 / 2 : ℝ) * c ^ 2)) * (lam ^ k / k.factorial) *
        Real.Gamma (((k : ℝ) + 1) / 2) *
        (2 * ‖x‖ / (c * (lam + mu))) ^ ((k : ℝ) / 2) *
        Real.besselK ((k : ℝ) / 2) ((lam + mu) * ‖x‖ / c) := rfl

/-- Infinite Macdonald Bessel series representing the heavy-particle stationary pollution
density `p_h(x)`. -/
def heavyParticleSeries (lam mu c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' k : ℕ, heavyParticleSeriesTerm lam mu c x k

/-- Unfolding formula for `heavyParticleSeries`. -/
theorem heavyParticleSeries_def (lam mu c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    heavyParticleSeries lam mu c x = ∑' k : ℕ, heavyParticleSeriesTerm lam mu c x k := rfl

/-- Each term in the Macdonald Bessel series for `p_h(x)` is strictly positive when `0 < λ`,
`0 < μ`, `0 < c`, and `x ≠ 0`. -/
theorem heavyParticleSeriesTerm_pos {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ) :
    0 < heavyParticleSeriesTerm lam mu c x k := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpi3 : 0 < Real.pi ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  have hgamma : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : 0 < (2 * ‖x‖ / (c * (lam + mu))) ^ ((k : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hbessel : 0 < Real.besselK ((k : ℝ) / 2) ((lam + mu) * ‖x‖ / c) :=
    Real.besselK_pos _ (by positivity)
  rw [heavyParticleSeriesTerm_def]
  positivity

private noncomputable def heavySeriesIntegrand (lam mu c : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (tau : ℝ) : ℝ :=
  (lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
    Real.exp (-(lam + mu) * tau) * (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2)

private lemma integral_heavySeriesIntegrand {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ) :
    (∫ tau in Ioi (‖x‖ / c), heavySeriesIntegrand lam mu c x k tau) =
      heavyParticleSeriesTerm lam mu c x k := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have hbeta : 0 < lam + mu := add_pos hlam hmu
  dsimp only [heavySeriesIntegrand]
  simp_rw [mul_assoc ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial))]
  rw [integral_const_mul, integral_exp_neg_mul_rpow_sub_sq k ha hbeta]
  rw [heavyParticleSeriesTerm_def]
  have hpi : Real.pi * Real.sqrt Real.pi = Real.pi ^ (3 / 2 : ℝ) := by
    calc Real.pi * Real.sqrt Real.pi
        = Real.pi ^ (1 : ℝ) * Real.pi ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = Real.pi ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add Real.pi_pos _ _).symm
      _ = Real.pi ^ (3 / 2 : ℝ) := by norm_num
  have harg1 : 2 * (‖x‖ / c) / (lam + mu) = 2 * ‖x‖ / (c * (lam + mu)) := by
    field_simp [hc.ne', hbeta.ne']
  have harg2 : (lam + mu) * (‖x‖ / c) = (lam + mu) * ‖x‖ / c := by ring
  rw [harg1, harg2, ← hpi]
  field_simp [hc.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma integrableOn_heavySeriesIntegrand {lam mu c : ℝ} (hc : 0 < c) (hbeta : 0 < lam + mu)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (k : ℕ) :
    IntegrableOn (heavySeriesIntegrand lam mu c x k) (Ioi (‖x‖ / c)) := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have himg : (fun u : ℝ ↦ (‖x‖ / c) * u) '' Ioi (1 : ℝ) = Ioi (‖x‖ / c) := by
    ext tau
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; nlinarith
    · intro htau; refine ⟨tau / (‖x‖ / c), (one_lt_div ha).mpr htau, mul_div_cancel₀ tau ha.ne'⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul (‖x‖ / c)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h)]
  have hcongr : EqOn (fun u : ℝ ↦ |(‖x‖ / c) * 1| •
      heavySeriesIntegrand lam mu c x k ((‖x‖ / c) * u))
      (fun u : ℝ ↦ ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
        (‖x‖ / c) ^ (k : ℝ)) *
        (Real.exp (-((lam + mu) * (‖x‖ / c)) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)))
      (Ioi 1) := by
    intro u (hu : 1 < u)
    have hu2 : 0 < u ^ 2 - 1 := by nlinarith
    dsimp only [heavySeriesIntegrand]
    have hexp2 : ((‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2) = (‖x‖ / c) ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_natCast (‖x‖ / c) 2, ← Real.rpow_mul ha.le]
      congr 1; ring
    have hapow : (‖x‖ / c) * (‖x‖ / c) ^ ((k : ℝ) - 1) = (‖x‖ / c) ^ (k : ℝ) := by
      calc (‖x‖ / c) * (‖x‖ / c) ^ ((k : ℝ) - 1)
          = (‖x‖ / c) ^ (1 : ℝ) * (‖x‖ / c) ^ ((k : ℝ) - 1) := by rw [Real.rpow_one]
        _ = (‖x‖ / c) ^ ((1 : ℝ) + ((k : ℝ) - 1)) := (Real.rpow_add ha _ _).symm
        _ = (‖x‖ / c) ^ (k : ℝ) := by ring_nf
    rw [mul_one, abs_of_pos ha, smul_eq_mul,
      show ((‖x‖ / c) * u) ^ 2 - (‖x‖ / c) ^ 2 = (‖x‖ / c) ^ 2 * (u ^ 2 - 1) by ring,
      Real.mul_rpow (sq_nonneg _) hu2.le, hexp2]
    calc (‖x‖ / c) * ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
            Real.exp (-(lam + mu) * ((‖x‖ / c) * u)) *
            ((‖x‖ / c) ^ ((k : ℝ) - 1) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)))
        = ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
            ((‖x‖ / c) * (‖x‖ / c) ^ ((k : ℝ) - 1))) *
            (Real.exp (-((lam + mu) * (‖x‖ / c)) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by
          ring_nf
      _ = ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
            (‖x‖ / c) ^ (k : ℝ)) *
            (Real.exp (-((lam + mu) * (‖x‖ / c)) * u) * (u ^ 2 - 1) ^ (((k : ℝ) - 1) / 2)) := by
          rw [hapow]
  exact IntegrableOn.congr_fun
    ((integrableOn_unitBesselRad k (mul_pos hbeta ha)).const_mul _)
    hcongr.symm measurableSet_Ioi

private lemma heavyParticleSeriesTerm_le_geom {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    heavyParticleSeriesTerm lam mu c x k ≤
      (lam * mu / (2 * Real.pi * c ^ 2)) * (lam / (lam + mu)) ^ k := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have hbeta : 0 < lam + mu := add_pos hlam hmu
  rw [← integral_heavySeriesIntegrand hlam hmu hc hx k]
  have hk_gt : (-1 : ℝ) < (k : ℝ) - 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdom : IntegrableOn (fun tau : ℝ ↦
      ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial)) *
        (tau ^ ((k : ℝ) - 1) * Real.exp (-(lam + mu) * tau))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ) - 1) (b := lam + mu)
      hk_gt one_pos hbeta).congr_fun (fun tau _ ↦ by simp [Real.rpow_one])
      measurableSet_Ioi).const_mul _
  have hle_int : (∫ tau in Ioi (‖x‖ / c), heavySeriesIntegrand lam mu c x k tau) ≤
      ∫ tau in Ioi (0 : ℝ), ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial)) *
        (tau ^ ((k : ℝ) - 1) * Real.exp (-(lam + mu) * tau)) := by
    calc (∫ tau in Ioi (‖x‖ / c), heavySeriesIntegrand lam mu c x k tau)
        ≤ ∫ tau in Ioi (‖x‖ / c),
            ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial)) *
              (tau ^ ((k : ℝ) - 1) * Real.exp (-(lam + mu) * tau)) := by
          refine setIntegral_mono_on (integrableOn_heavySeriesIntegrand hc hbeta hx k)
            (hdom.mono_set (Ioi_subset_Ioi ha.le)) measurableSet_Ioi ?_
          intro tau (htau : ‖x‖ / c < tau)
          have htau_pos : 0 < tau := ha.trans htau
          have hsub_pos : 0 < tau ^ 2 - (‖x‖ / c) ^ 2 := by nlinarith
          have hsub_le : tau ^ 2 - (‖x‖ / c) ^ 2 ≤ tau ^ 2 := by nlinarith
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hexp_nonneg : 0 ≤ ((k : ℝ) - 1) / 2 := by linarith
          have hrpow_le : (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2) ≤
              tau ^ ((k : ℝ) - 1) := by
            calc (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2)
                ≤ (tau ^ 2) ^ (((k : ℝ) - 1) / 2) :=
                  Real.rpow_le_rpow hsub_pos.le hsub_le hexp_nonneg
              _ = tau ^ ((k : ℝ) - 1) := by
                  rw [← Real.rpow_natCast tau 2, ← Real.rpow_mul htau_pos.le]
                  congr 1; ring
          dsimp only [heavySeriesIntegrand]
          have hpref : 0 ≤ (lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) := by
            positivity
          calc (lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
                  Real.exp (-(lam + mu) * tau) * (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2)
              ≤ (lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
                  Real.exp (-(lam + mu) * tau) * tau ^ ((k : ℝ) - 1) := by gcongr
            _ = ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial)) *
                  (tau ^ ((k : ℝ) - 1) * Real.exp (-(lam + mu) * tau)) := by ring
      _ ≤ ∫ tau in Ioi (0 : ℝ), ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial)) *
            (tau ^ ((k : ℝ) - 1) * Real.exp (-(lam + mu) * tau)) := by
          refine setIntegral_mono_set hdom ?_ (ae_of_all _ fun _ hx ↦ Ioi_subset_Ioi ha.le hx)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with tau (htau : 0 < tau)
          positivity
  have hgamma_eval : (∫ tau in Ioi (0 : ℝ),
      ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial)) *
        (tau ^ ((k : ℝ) - 1) * Real.exp (-(lam + mu) * tau))) =
      (lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
        (Real.Gamma k * (lam + mu) ^ (-(k : ℝ))) := by
    rw [integral_const_mul]
    have hg :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ)) hbeta
    have hg' : (∫ tau in Ioi (0 : ℝ), tau ^ ((k : ℝ) - 1) * Real.exp (-(lam + mu) * tau)) =
        (1 / (lam + mu)) ^ (k : ℝ) * Real.Gamma (k : ℝ) := by
      convert hg using 2
      ext tau
      rw [neg_mul]
    rw [hg', one_div, Real.inv_rpow hbeta.le, ← Real.rpow_neg hbeta.le,
      mul_comm ((lam + mu) ^ (-(k : ℝ)))]
  rw [hgamma_eval] at hle_int
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg hbeta.le, Real.rpow_add_one hbeta.ne', Real.rpow_natCast] at hle_int
  rw [Nat.succ_eq_add_one]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hb_ne : (lam + mu) ^ (m + 1) ≠ 0 := by positivity
  have hm1_ge : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  have hfrac : (lam * mu / (2 * Real.pi * c ^ 2)) *
      (lam ^ (m + 1) / (m + 1).factorial) *
      ((m.factorial : ℝ) * ((lam + mu) ^ m * (lam + mu))⁻¹) =
      ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ (m + 1) / (lam + mu) ^ (m + 1))) /
        (m + 1 : ℕ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hm_ne, hb_ne]
    ring
  rw [hfrac, ← div_pow] at hle_int
  exact hle_int.trans (div_le_self (by positivity) hm1_ge)

/-- Summability of the Macdonald Bessel series for `p_h(x)` whenever `0 < λ`, `0 < μ`, `0 < c`,
and `x ≠ 0`. -/
theorem heavyParticleSeries_summable {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Summable (heavyParticleSeriesTerm lam mu c x) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun k ↦ (heavyParticleSeriesTerm_pos hlam hmu hc hx (k + 1)).le)
    (fun k ↦ heavyParticleSeriesTerm_le_geom hlam hmu hc hx (by omega)) ?_
  have hratio : lam / (lam + mu) < 1 := (div_lt_one (add_pos hlam hmu)).mpr (by linarith)
  have hgeom := (summable_geometric_of_lt_one (by positivity) hratio).mul_left
    ((lam * mu / (2 * Real.pi * c ^ 2)) * (lam / (lam + mu)))
  refine hgeom.congr fun k ↦ ?_
  rw [pow_succ']
  ring

/-- **Theorem 1**: for `0 < λ`, `0 < μ`, `0 < c`, and `x ≠ 0`, the stationary
probability density `p_h(x)` in the heavy-particle model equals the Macdonald Bessel series
`(λ μ / (2 π^(3/2) c²)) ∑_{k=0}^∞ (λ^k / k!) Γ((k+1)/2) (2 ‖x‖ / (c(λ+μ)))^(k/2)`
`K_{k/2}((λ+μ)‖x‖/c)`. -/
theorem heavyParticleDensity_eq_besselKSeries {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    heavyParticleDensity lam mu c x = heavyParticleSeries lam mu c x := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have hbeta : 0 < lam + mu := add_pos hlam hmu
  have hF_int : ∀ k : ℕ, Integrable (heavySeriesIntegrand lam mu c x k)
      (volume.restrict (Ioi (‖x‖ / c))) := fun k ↦
    integrableOn_heavySeriesIntegrand hc hbeta hx k
  have hF_sum : Summable fun k : ℕ ↦
      ∫ tau in Ioi (‖x‖ / c), ‖heavySeriesIntegrand lam mu c x k tau‖ := by
    have heq : (fun k : ℕ ↦ ∫ tau in Ioi (‖x‖ / c), ‖heavySeriesIntegrand lam mu c x k tau‖) =
        heavyParticleSeriesTerm lam mu c x := by
      ext k
      rw [← integral_heavySeriesIntegrand hlam hmu hc hx k]
      refine setIntegral_congr_fun measurableSet_Ioi fun tau (htau : ‖x‖ / c < tau) ↦ ?_
      have hsub : 0 < tau ^ 2 - (‖x‖ / c) ^ 2 := by nlinarith
      dsimp only [heavySeriesIntegrand]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [heq]
    exact heavyParticleSeries_summable hlam hmu hc hx
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [integral_heavySeriesIntegrand hlam hmu hc hx] at hswap
  rw [heavyParticleSeries_def, hswap, heavyParticleDensity_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun tau (htau : ‖x‖ / c < tau) ↦ ?_
  have hsub_pos : 0 < tau ^ 2 - (‖x‖ / c) ^ 2 := by nlinarith
  have hrad : c ^ 2 * tau ^ 2 - ‖x‖ ^ 2 = c ^ 2 * (tau ^ 2 - (‖x‖ / c) ^ 2) := by
    field_simp [hc.ne']
  have hsqrt : Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2) = c * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hexp_sum : Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) =
      ∑' k : ℕ, (lam * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) ^ k / k.factorial := by
    rw [hsqrt, show (lam / c) * (c * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) =
      lam * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) by field_simp [hc.ne'], Real.exp_eq_exp_ℝ]
    exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _
  rw [hexp_sum, ← tsum_div_const, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp only [heavySeriesIntegrand]
  have hpow_rad : Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ^ k /
      Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) =
      (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2) := by
    calc Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ^ k / Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)
        = ((tau ^ 2 - (‖x‖ / c) ^ 2) ^ (1 / 2 : ℝ)) ^ k *
            ((tau ^ 2 - (‖x‖ / c) ^ 2) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv]
      _ = (tau ^ 2 - (‖x‖ / c) ^ 2) ^ ((1 / 2 : ℝ) * (k : ℝ)) *
            (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hsub_pos.le, ← Real.rpow_neg hsub_pos.le]
      _ = (tau ^ 2 - (‖x‖ / c) ^ 2) ^ ((1 / 2 : ℝ) * (k : ℝ) + -(1 / 2 : ℝ)) :=
          (Real.rpow_add hsub_pos _ _).symm
      _ = (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2) := by congr 1; ring
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  calc lam * mu / (2 * Real.pi * c) *
          (Real.exp (-(lam + mu) * tau) *
            ((lam * Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) ^ k / k.factorial /
              Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)))
      = (lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
          Real.exp (-(lam + mu) * tau) *
          (Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2) ^ k / Real.sqrt (tau ^ 2 - (‖x‖ / c) ^ 2)) := by
        rw [hsqrt, mul_pow]
        field_simp [hc.ne', Real.pi_ne_zero, hk_ne, hsq_ne]
    _ = (lam * mu / (2 * Real.pi * c ^ 2)) * (lam ^ k / k.factorial) *
          Real.exp (-(lam + mu) * tau) * (tau ^ 2 - (‖x‖ / c) ^ 2) ^ (((k : ℝ) - 1) / 2) := by
        rw [hpow_rad]

/-- Strict positivity of `heavyParticleDensity lam mu c x` for `0 < λ`, `0 < μ`, `0 < c`, and
`x ≠ 0`. -/
theorem heavyParticleDensity_pos {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < heavyParticleDensity lam mu c x := by
  rw [heavyParticleDensity_eq_besselKSeries hlam hmu hc hx, heavyParticleSeries_def]
  exact (heavyParticleSeries_summable hlam hmu hc hx).tsum_pos
    (fun k ↦ (heavyParticleSeriesTerm_pos hlam hmu hc hx k).le) 0
    (heavyParticleSeriesTerm_pos hlam hmu hc hx 0)

private lemma heavyParticleDensity_eq_cosh_integral {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    heavyParticleDensity lam mu c x =
      (lam * mu / (2 * Real.pi * c ^ 2)) *
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(‖x‖ / c) * ((lam + mu) * Real.cosh t - lam * Real.sinh t)) := by
  have ha : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  have himg : (fun t : ℝ ↦ (‖x‖ / c) * Real.cosh t) '' Ioi (0 : ℝ) = Ioi (‖x‖ / c) := by
    ext tau
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      nlinarith [Real.one_lt_cosh.mpr ht.ne']
    · intro htau
      refine ⟨Real.arcosh (tau / (‖x‖ / c)),
        Real.arcosh_pos ((one_lt_div ha).mpr htau), ?_⟩
      rw [Real.cosh_arcosh ((one_lt_div ha).mpr htau).le, mul_div_cancel₀ tau ha.ne']
  have hinj : InjOn (fun t : ℝ ↦ (‖x‖ / c) * Real.cosh t) (Ioi 0) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have hcosh := mul_left_cancel₀ ha.ne' h
    rw [← Real.arcosh_cosh ht₁.le, ← Real.arcosh_cosh ht₂.le, hcosh]
  rw [heavyParticleDensity_def, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((Real.hasDerivAt_cosh t).const_mul (‖x‖ / c)).hasDerivWithinAt) hinj]
  have hcongr : (∫ t in Ioi (0 : ℝ),
      |(‖x‖ / c) * Real.sinh t| •
        (Real.exp (-(lam + mu) * ((‖x‖ / c) * Real.cosh t)) *
          (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * ((‖x‖ / c) * Real.cosh t) ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * ((‖x‖ / c) * Real.cosh t) ^ 2 - ‖x‖ ^ 2)))) =
      ∫ t in Ioi (0 : ℝ), (1 / c) *
        Real.exp (-(‖x‖ / c) * ((lam + mu) * Real.cosh t - lam * Real.sinh t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hsq : c ^ 2 * ((‖x‖ / c) * Real.cosh t) ^ 2 - ‖x‖ ^ 2 = (‖x‖ * Real.sinh t) ^ 2 := by
      have hcs : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
      calc c ^ 2 * ((‖x‖ / c) * Real.cosh t) ^ 2 - ‖x‖ ^ 2
          = ‖x‖ ^ 2 * (Real.cosh t ^ 2 - 1) := by field_simp [hc.ne']
        _ = (‖x‖ * Real.sinh t) ^ 2 := by rw [hcs]; ring
    rw [abs_of_pos (mul_pos ha hsinh), smul_eq_mul, hsq,
      Real.sqrt_sq (mul_nonneg (norm_nonneg x) hsinh.le)]
    have hexp_eq : -(lam + mu) * ((‖x‖ / c) * Real.cosh t) + (lam / c) * (‖x‖ * Real.sinh t) =
        -(‖x‖ / c) * ((lam + mu) * Real.cosh t - lam * Real.sinh t) := by
      field_simp [hc.ne']; ring
    have hcomb : Real.exp (-(lam + mu) * ((‖x‖ / c) * Real.cosh t)) *
        Real.exp ((lam / c) * (‖x‖ * Real.sinh t)) =
        Real.exp (-(‖x‖ / c) * ((lam + mu) * Real.cosh t - lam * Real.sinh t)) := by
      rw [← Real.exp_add, hexp_eq]
    have hx_ne : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
    calc (‖x‖ / c) * Real.sinh t *
            (Real.exp (-(lam + mu) * ((‖x‖ / c) * Real.cosh t)) *
              (Real.exp ((lam / c) * (‖x‖ * Real.sinh t)) / (‖x‖ * Real.sinh t)))
        = ((‖x‖ / c) * Real.sinh t / (‖x‖ * Real.sinh t)) *
            (Real.exp (-(lam + mu) * ((‖x‖ / c) * Real.cosh t)) *
              Real.exp ((lam / c) * (‖x‖ * Real.sinh t))) := by ring
      _ = (1 / c) * Real.exp (-(‖x‖ / c) * ((lam + mu) * Real.cosh t - lam * Real.sinh t)) := by
          rw [hcomb]; field_simp [hc.ne', hx_ne, hsinh.ne']
  rw [hcongr, integral_const_mul]
  field_simp [hc.ne', Real.pi_ne_zero]

private lemma integrableOn_cosh_sinh_decay {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * ((lam + mu) * Real.cosh t - lam * Real.sinh t)))
      (Ioi (0 : ℝ)) := by
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * (mu * Real.cosh t))) (Ioi (0 : ℝ)) := by
    simpa [mul_assoc] using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 (mul_pos hr hmu)
  refine hbase.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hcs : Real.sinh t ≤ Real.cosh t := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hdiff : mu * Real.cosh t ≤ (lam + mu) * Real.cosh t - lam * Real.sinh t := by nlinarith
  nlinarith

/-- Radial decay of the heavy-particle stationary density away from the source: for `0 < λ`,
`0 < μ`, `0 < c`, `x₁ ≠ 0`, and `‖x₁‖ ≤ ‖x₂‖`, `p_h(x₂) ≤ p_h(x₁)`. -/
theorem heavyParticleDensity_anti_norm {lam mu c : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ ≠ 0) (hnorm : ‖x₁‖ ≤ ‖x₂‖) :
    heavyParticleDensity lam mu c x₂ ≤ heavyParticleDensity lam mu c x₁ := by
  have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
  have hx₂ : x₂ ≠ 0 := norm_pos_iff.mp (hx₁_pos.trans_le hnorm)
  rw [heavyParticleDensity_eq_cosh_integral hlam hmu hc hx₁,
    heavyParticleDensity_eq_cosh_integral hlam hmu hc hx₂]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_cosh_sinh_decay hlam hmu (div_pos (hx₁_pos.trans_le hnorm) hc))
    (integrableOn_cosh_sinh_decay hlam hmu (div_pos hx₁_pos hc)) measurableSet_Ioi ?_)
    (by positivity)
  intro t _
  rw [Real.exp_le_exp]
  have hcs : Real.sinh t ≤ Real.cosh t := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hpos_coeff : 0 ≤ (lam + mu) * Real.cosh t - lam * Real.sinh t := by
    have h1 : 0 ≤ lam * (Real.cosh t - Real.sinh t) + mu * Real.cosh t := by
      have : 0 < Real.cosh t := Real.cosh_pos t
      positivity
    linarith
  have hr_le : ‖x₁‖ / c ≤ ‖x₂‖ / c := div_le_div_of_nonneg_right hnorm hc.le
  nlinarith

end Papers.arxiv_2511_08116
