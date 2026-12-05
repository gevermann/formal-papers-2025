module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.LpBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Space-Time Brownian Integrals `W_n, H_n, K_n, M_n` and Multivariate Gaussian Moments

This module formalizes the polynomial space-time Brownian functionals `(W_n, H_n, K_n, M_n)`
introduced in `arXiv:2508.16485v1` (`def:W_K_K`, `eq:M_definition`), together with:
* `thm:general_multivariate_bound` (`eq:general_multivariate_bound`): `L_{2p}` moment bounds for
  centered multivariate Gaussians via `TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal`
  and Jensen's power-sum inequality;
* `thm:levy_space_time_1_2` (`eq:levy_space_time_1_2`) and `eq:levy_space_time_3`: deterministic
  Fubini identities for single, double, and triple Brownian time integrals;
* `measurable_intervalIntegral_of_continuous_of_measurable`: measurability of interval integrals
  relative to arbitrary sub-σ-algebras via equidistant Riemann sums.

## Source correspondence

* `def:W_K_K`, `thm:levy_space_time_1_2`, `thm:general_multivariate_bound`, `eq:M_definition`, and
  `eq:levy_space_time_3` in `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Multivariate Centered Gaussian `L_{2p}` Moment Bound (`thm:general_multivariate_bound`) -/

section MultivariateGaussianBound

/-- If each coordinate `Z ω i` of a measurable map `Z : Ω → EuclideanSpace ℝ (Fin d)` has centered
Gaussian law `gaussianReal 0 ⟨σ ^ 2, _⟩`, then `Z` belongs to `L_n(P)` for every `n : ℕ`. -/
theorem memLp_of_coord_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : Measurable Z) {σ : ℝ}
    (hZ_law : ∀ i : Fin d,
      HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (n : ℕ) :
    MemLp Z n P := by
  have hcoord : ∀ i : Fin d, MemLp (fun ω ↦ Z ω i) n P := fun i ↦
    (hZ_law i).memLp (memLp_id_gaussianReal' n (by simp))
  have hsum : MemLp (fun ω ↦ ∑ i : Fin d, ‖Z ω i‖) n P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hcoord i).norm
  refine hsum.mono' hZ_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin d ↦ |Z ω i|)
      fun _ _ ↦ abs_nonneg _)

/-- **Multivariate centered Gaussian `L_{2p}` bound (`thm:general_multivariate_bound`)**:
if `Z : Ω → EuclideanSpace ℝ (Fin d)` has centered Gaussian coordinates with variance `σ ^ 2`,
then for all `p ≥ 1`,
`lpNorm Z (2 * p : ℕ) P ≤ ((2 * p - 1)‼ : ℝ) ^ (1 / (2 * p)) * √(σ ^ 2 * d)`. -/
theorem general_multivariate_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : Measurable Z) {σ : ℝ}
    (hZ_law : ∀ i : Fin d,
      HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {p : ℕ} (hp : 1 ≤ p) :
    lpNorm Z ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (σ ^ 2 * d) := by
  have hmem : MemLp Z (2 * p : ℕ) P := memLp_of_coord_hasLaw_gaussianReal hZ_meas hZ_law (2 * p)
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have h2p_coe : ((2 * p : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (p : ℝ)) := by
    norm_cast
  rw [h2p_coe, lpNorm_eq_integral_rpow h2p_pos hZ_meas.aestronglyMeasurable]
  rcases eq_or_ne d 0 with rfl | hd0
  · have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ Subsingleton.elim _ _
    simp only [hZ0, norm_zero, Real.zero_rpow h2p_pos.ne', integral_zero]
    rw [Real.zero_rpow (by positivity)]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  · have hcoord_mom : ∀ i : Fin d,
        ∫ ω, (Z ω i) ^ (2 * p) ∂P = (σ ^ 2) ^ p * (Nat.doubleFactorial (2 * p - 1) : ℝ) := by
      intro i
      change ∫ ω, ((fun x : ℝ ↦ x ^ (2 * p)) ∘ fun ω ↦ Z ω i) ω ∂P = _
      rw [(hZ_law i).integral_comp (f := fun x : ℝ ↦ x ^ (2 * p)) (by fun_prop)]
      have hi := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
        0 ⟨σ ^ 2, sq_nonneg σ⟩ p
      simp only [sub_zero] at hi
      exact hi
    have hpt : ∀ ω, ‖Z ω‖ ^ (2 * (p : ℝ)) ≤
        (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (Z ω i) ^ (2 * p) := by
      intro ω
      have hnat : ‖Z ω‖ ^ (2 * (p : ℝ)) = ‖Z ω‖ ^ (2 * p) := by
        norm_cast
      rw [hnat, pow_mul, EuclideanSpace.real_norm_sq_eq]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      have hpow := pow_sum_le_card_mul_sum_pow
        (s := Finset.univ) (f := fun i : Fin d ↦ (Z ω i) ^ 2) (fun _ _ ↦ sq_nonneg _) k
      simp only [Finset.card_univ, Fintype.card_fin] at hpow
      refine hpow.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, mul_comm 2 (k + 1)]
    have hint_coord : ∀ i : Fin d, Integrable (fun ω ↦ (Z ω i) ^ (2 * p)) P := fun i ↦ by
      have hm_id := memLp_id_gaussianReal' (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)
        ((2 * p : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)
      have hm := ((hZ_law i).memLp hm_id).integrable_norm_pow'
      refine hm.congr (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
    have hint_lhs : Integrable (fun ω ↦ ‖Z ω‖ ^ (2 * (p : ℝ))) P := by
      have hm := hmem.integrable_norm_pow'
      refine hm.congr (.of_forall fun ω ↦ ?_)
      norm_cast
    have hint_rhs : Integrable (fun ω ↦ (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (Z ω i) ^ (2 * p)) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul _
    have hmoment : ∫ ω, ‖Z ω‖ ^ (2 * (p : ℝ)) ∂P ≤
        (Nat.doubleFactorial (2 * p - 1) : ℝ) * (σ ^ 2 * d) ^ p := by
      calc ∫ ω, ‖Z ω‖ ^ (2 * (p : ℝ)) ∂P
          ≤ ∫ ω, ((d : ℝ) ^ (p - 1) * ∑ i : Fin d, (Z ω i) ^ (2 * p)) ∂P :=
            integral_mono hint_lhs hint_rhs hpt
        _ = (d : ℝ) ^ (p - 1) * ∑ i : Fin d, ∫ ω, (Z ω i) ^ (2 * p) ∂P := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
        _ = (d : ℝ) ^ (p - 1) * ((d : ℝ) * ((σ ^ 2) ^ p *
              (Nat.doubleFactorial (2 * p - 1) : ℝ))) := by
            simp_rw [hcoord_mom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (Nat.doubleFactorial (2 * p - 1) : ℝ) * ((σ ^ 2) ^ p * ((d : ℝ) ^ (p - 1) * d)) := by
            ring
        _ = (Nat.doubleFactorial (2 * p - 1) : ℝ) * (σ ^ 2 * d) ^ p := by
            congr 1
            rw [mul_pow, ← pow_succ (d : ℝ) (p - 1), Nat.sub_add_cancel hp]
    have hrpow : (∫ ω, ‖Z ω‖ ^ (2 * (p : ℝ)) ∂P) ^ (1 / (2 * (p : ℝ))) ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) * (σ ^ 2 * d) ^ p) ^ (1 / (2 * (p : ℝ))) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hmoment (by positivity)
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 1
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

end MultivariateGaussianBound

/-! ### Pathwise Polynomial Integrals `W_n, H_n, K_n, M_n` and Deterministic Fubini Identities -/

section DeterministicLevyArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Brownian / path increment `w(t) - w(s)`. -/
def pathInc (w : ℝ → E) (s t : ℝ) : E := w t - w s

/-- Increment `W_n = w(t₁) - w(t₀)` (`def:W_K_K`). -/
def pathW (w : ℝ → E) (t₀ t₁ : ℝ) : E := w t₁ - w t₀

/-- Shifted first Legendre integral `H_n` (`def:W_K_K`). -/
def pathH (w : ℝ → E) (t₀ t₁ : ℝ) : E :=
  let h := t₁ - t₀
  h⁻¹ • ∫ t in t₀..t₁, (w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)

/-- Shifted second Legendre integral `K_n` (`def:W_K_K`). -/
def pathK (w : ℝ → E) (t₀ t₁ : ℝ) : E :=
  let h := t₁ - t₀
  (h ^ 2)⁻¹ • ∫ t in t₀..t₁,
    (h / 2 - (t - t₀)) • ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀))

/-- Shifted third Legendre integral `M_n` (`eq:M_definition`). -/
def pathM (w : ℝ → E) (t₀ t₁ : ℝ) : E :=
  let h := t₁ - t₀
  (h ^ 3)⁻¹ • ∫ t in t₀..t₁,
    (h ^ 2 / 10 - (t - t₀) * h / 2 + (t - t₀) ^ 2 / 2) •
      ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem pathW_eq_sub (w : ℝ → E) (t₀ t₁ : ℝ) : pathW w t₀ t₁ = w t₁ - w t₀ := by
  rw [pathW]

private lemma intervalIntegral_poly3 (c₀ c₁ c₂ c₃ a : ℝ) :
    ∫ u in (0 : ℝ)..a, (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) =
      c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 + c₃ * a ^ 4 / 4 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun x : ℝ ↦ c₀ * x + c₁ * x ^ 2 / 2 + c₂ * x ^ 3 / 3 + c₃ * x ^ 4 / 4)
        (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) u := by
    intro u _
    have h0 := (hasDerivAt_id u).const_mul c₀
    have h1 := ((hasDerivAt_pow 2 u).const_mul c₁).div_const 2
    have h2 := ((hasDerivAt_pow 3 u).const_mul c₂).div_const 3
    have h3 := ((hasDerivAt_pow 4 u).const_mul c₃).div_const 4
    convert ((h0.add h1).add h2).add h3 using 1
    · ext x; simp only [Pi.add_apply, id_eq]
    · ring
  have hc : Continuous (fun u : ℝ ↦ c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 a)
  simpa using hftc

theorem pathH_eq_shifted {w : ℝ → E} (hw : Continuous w) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    pathH w t₀ t₁ =
      (t₁ - t₀)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀), (w (t₀ + u) - w t₀)) -
        (1 / 2 : ℝ) • (w t₁ - w t₀) := by
  set h := t₁ - t₀
  have hh : h ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [pathH]
  change h⁻¹ • ∫ t in t₀..t₁, (w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀) = _
  have hshift : ∫ t in t₀..t₁, ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)) =
      ∫ u in (0 : ℝ)..h, ((w (t₀ + u) - w t₀) - (u / h) • (w t₁ - w t₀)) := by
    have hs := intervalIntegral.integral_comp_add_left
      (fun t ↦ (w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)) t₀ (a := 0) (b := h)
    simpa [h, add_sub_cancel] using hs.symm
  have hc1 : Continuous (fun u : ℝ ↦ w (t₀ + u) - w t₀) :=
    (hw.comp (continuous_const.add continuous_id)).sub continuous_const
  have hc2 : Continuous (fun u : ℝ ↦ (u / h) • (w t₁ - w t₀)) :=
    (continuous_id.div_const h).smul continuous_const
  rw [hshift, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h)
    (hc2.intervalIntegrable 0 h), smul_sub]
  congr 1
  have hu : ∫ u in (0 : ℝ)..h, (u / h) • (w t₁ - w t₀) = (h / 2) • (w t₁ - w t₀) := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hfun : (fun u : ℝ ↦ u / h) = fun u ↦ 0 + h⁻¹ * u + 0 * u ^ 2 + 0 * u ^ 3 := by
      ext u; field_simp; ring
    rw [hfun, intervalIntegral_poly3]
    field_simp
    ring
  rw [hu, smul_smul]
  congr 1
  field_simp

theorem pathK_eq_shifted {w : ℝ → E} (hw : Continuous w) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    pathK w t₀ t₁ =
      ((t₁ - t₀) ^ 2)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
          ((t₁ - t₀) / 2 - u) • (w (t₀ + u) - w t₀)) +
        (1 / 12 : ℝ) • (w t₁ - w t₀) := by
  set h := t₁ - t₀
  have hh : h ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [pathK]
  change (h ^ 2)⁻¹ • ∫ t in t₀..t₁,
      (h / 2 - (t - t₀)) • ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)) = _
  have hshift :
      ∫ t in t₀..t₁, (h / 2 - (t - t₀)) • ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)) =
      ∫ u in (0 : ℝ)..h, (h / 2 - u) • ((w (t₀ + u) - w t₀) - (u / h) • (w t₁ - w t₀)) := by
    have hs := intervalIntegral.integral_comp_add_left
      (fun t ↦ (h / 2 - (t - t₀)) • ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)))
      t₀ (a := 0) (b := h)
    simpa [h, add_sub_cancel] using hs.symm
  have heq_fn : (fun u : ℝ ↦ (h / 2 - u) • ((w (t₀ + u) - w t₀) - (u / h) • (w t₁ - w t₀))) =
      fun u ↦ (h / 2 - u) • (w (t₀ + u) - w t₀) -
        ((h / 2 - u) * (u / h)) • (w t₁ - w t₀) := by
    ext u
    simp only [smul_sub, smul_smul]
  have hc1 : Continuous (fun u : ℝ ↦ (h / 2 - u) • (w (t₀ + u) - w t₀)) :=
    (continuous_const.sub continuous_id).smul
      ((hw.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hc2 : Continuous (fun u : ℝ ↦ ((h / 2 - u) * (u / h)) • (w t₁ - w t₀)) :=
    ((continuous_const.sub continuous_id).mul (continuous_id.div_const h)).smul continuous_const
  rw [hshift, heq_fn, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h)
    (hc2.intervalIntegrable 0 h), smul_sub]
  have hpoly : ∫ u in (0 : ℝ)..h, ((h / 2 - u) * (u / h)) • (w t₁ - w t₀) =
      (-(h ^ 2 / 12)) • (w t₁ - w t₀) := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hfun : (fun u : ℝ ↦ (h / 2 - u) * (u / h)) =
        fun u ↦ 0 + (1 / 2 : ℝ) * u + (-h⁻¹) * u ^ 2 + 0 * u ^ 3 := by
      ext u; field_simp; ring
    rw [hfun, intervalIntegral_poly3]
    field_simp; ring
  rw [hpoly, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

theorem pathM_eq_shifted {w : ℝ → E} (hw : Continuous w) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    pathM w t₀ t₁ =
      ((t₁ - t₀) ^ 3)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
          ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) • (w (t₀ + u) - w t₀)) -
        (1 / 120 : ℝ) • (w t₁ - w t₀) := by
  set h := t₁ - t₀
  have hh : h ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [pathM]
  change (h ^ 3)⁻¹ • ∫ t in t₀..t₁,
      (h ^ 2 / 10 - (t - t₀) * h / 2 + (t - t₀) ^ 2 / 2) •
        ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)) = _
  have hshift :
      ∫ t in t₀..t₁, (h ^ 2 / 10 - (t - t₀) * h / 2 + (t - t₀) ^ 2 / 2) •
        ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)) =
      ∫ u in (0 : ℝ)..h, (h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) •
        ((w (t₀ + u) - w t₀) - (u / h) • (w t₁ - w t₀)) := by
    have hs := intervalIntegral.integral_comp_add_left
      (fun t ↦ (h ^ 2 / 10 - (t - t₀) * h / 2 + (t - t₀) ^ 2 / 2) •
        ((w t - w t₀) - ((t - t₀) / h) • (w t₁ - w t₀)))
      t₀ (a := 0) (b := h)
    simpa [h, add_sub_cancel] using hs.symm
  have heq_fn :
      (fun u : ℝ ↦ (h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) •
        ((w (t₀ + u) - w t₀) - (u / h) • (w t₁ - w t₀))) =
      fun u ↦ (h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) • (w (t₀ + u) - w t₀) -
        ((h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) * (u / h)) • (w t₁ - w t₀) := by
    ext u
    simp only [smul_sub, smul_smul]
  have hc1 : Continuous (fun u : ℝ ↦ (h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) • (w (t₀ + u) - w t₀)) :=
    (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
      ((continuous_pow 2).div_const 2))).smul
      ((hw.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hc2 : Continuous (fun u : ℝ ↦
      ((h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) * (u / h)) • (w t₁ - w t₀)) :=
    ((((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
      ((continuous_pow 2).div_const 2)).mul (continuous_id.div_const h))).smul continuous_const
  rw [hshift, heq_fn, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h)
    (hc2.intervalIntegrable 0 h), smul_sub]
  have hpoly : ∫ u in (0 : ℝ)..h, ((h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) * (u / h)) •
      (w t₁ - w t₀) = (h ^ 3 / 120) • (w t₁ - w t₀) := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hfun : (fun u : ℝ ↦ (h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2) * (u / h)) =
        fun u ↦ 0 + (h / 10) * u + (-1 / 2 : ℝ) * u ^ 2 + (2 * h)⁻¹ * u ^ 3 := by
      ext u; field_simp; ring
    rw [hfun, intervalIntegral_poly3]
    field_simp; ring
  rw [hpoly, smul_smul]
  congr 2
  field_simp

/-- Single space-time integral identity (`eq:levy_space_time_1_2`(1)) for any continuous path
`w`. -/
theorem levy_space_time_one {w : ℝ → E} (hw : Continuous w) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    ∫ r₁ in t₀..t₁, (w r₁ - w t₀) =
      ((1 / 2 : ℝ) * (t₁ - t₀)) • pathW w t₀ t₁ + (t₁ - t₀) • pathH w t₀ t₁ := by
  set h := t₁ - t₀
  have hh : h ≠ 0 := (sub_pos.mpr hlt).ne'
  have hL : ∫ r₁ in t₀..t₁, (w r₁ - w t₀) = ∫ u in (0 : ℝ)..h, (w (t₀ + u) - w t₀) := by
    have hs := intervalIntegral.integral_comp_add_left (fun r ↦ w r - w t₀) t₀ (a := 0) (b := h)
    simpa [h, add_sub_cancel] using hs.symm
  rw [hL, pathH_eq_shifted hw hlt, pathW_eq_sub]
  simp only [smul_sub, smul_smul]
  dsimp only [h]
  rw [mul_inv_cancel₀ hh, one_smul]
  module

private lemma intervalIntegral_double_swap {f : ℝ → E} (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) :
    ∫ r₁ in (0 : ℝ)..a, ∫ r₂ in (0 : ℝ)..r₁, f r₂ =
      ∫ u in (0 : ℝ)..a, (a - u) • f u := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc 0 a ∧ p.2 ∈ Ioc 0 p.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ℝ × ℝ | (0 < p.1 ∧ p.1 ≤ a) ∧ (0 < p.2 ∧ p.2 ≤ p.1)}
    refine (measurableSet_lt measurable_const measurable_fst |>.inter
      (measurableSet_le measurable_fst measurable_const)).inter
      (measurableSet_lt measurable_const measurable_snd |>.inter
        (measurableSet_le measurable_snd measurable_fst))
  let g : ℝ → ℝ → E := fun r₁ r₂ ↦ S.indicator (fun p : ℝ × ℝ ↦ f p.2) (r₁, r₂)
  have hg_int : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 a))) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2) (Icc 0 a ×ˢ Icc 0 a) :=
      (hf.comp continuous_snd).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
    have hmeas : AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 a))) :=
      (hf.comp continuous_snd).aestronglyMeasurable.indicator hS
    refine Integrable.of_bound hmeas (max M 0) (.of_forall fun p ↦ ?_)
    change ‖S.indicator (fun p : ℝ × ℝ ↦ f p.2) p‖ ≤ max M 0
    by_cases hps : p ∈ S
    · rw [Set.indicator_of_mem hps]
      exact (hM p ⟨Ioc_subset_Icc_self hps.1,
        Ioc_subset_Icc_self ⟨hps.2.1, hps.2.2.trans hps.1.2⟩⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hps, norm_zero]
      exact le_max_right _ _
  have hL : ∫ r₁ in (0 : ℝ)..a, ∫ r₂ in (0 : ℝ)..r₁, f r₂ =
      ∫ r₁ in Ioc 0 a, ∫ r₂ in Ioc 0 a, g r₁ r₂ := by
    rw [intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun r₁ hr₁ ↦ ?_
    rw [intervalIntegral.integral_of_le hr₁.1.le, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1 with r₂
    by_cases hr₂ : r₂ ∈ Ioc 0 r₁
    · have hp : (r₁, r₂) ∈ S := ⟨hr₁, hr₂⟩
      have hr₂a : r₂ ∈ Ioc 0 a := ⟨hr₂.1, hr₂.2.trans hr₁.2⟩
      simp only [g, Set.indicator_of_mem hr₂, Set.indicator_of_mem hr₂a, Set.indicator_of_mem hp]
    · have hp : (r₁, r₂) ∉ S := fun h ↦ hr₂ h.2
      rw [Set.indicator_of_notMem hr₂]
      by_cases hr₂a : r₂ ∈ Ioc 0 a
      · simp only [g, Set.indicator_of_mem hr₂a, Set.indicator_of_notMem hp]
      · rw [Set.indicator_of_notMem hr₂a]
  have hR : ∫ u in (0 : ℝ)..a, (a - u) • f u =
      ∫ u in Ioc 0 a, ∫ r₁ in Ioc 0 a, g r₁ u := by
    rw [intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hIcc : ∫ r₁ in Ioc 0 a, g r₁ u = ∫ r₁ in Icc u a, f u := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
      congr 1 with r₁
      by_cases h1 : r₁ ∈ Icc u a
      · have hr₁ : r₁ ∈ Ioc 0 a := ⟨hu.1.trans_le h1.1, h1.2⟩
        have hp : (r₁, u) ∈ S := ⟨hr₁, ⟨hu.1, h1.1⟩⟩
        simp only [g, Set.indicator_of_mem hr₁, Set.indicator_of_mem hp, Set.indicator_of_mem h1]
      · have hp : (r₁, u) ∉ S := fun h ↦ h1 ⟨h.2.2, h.1.2⟩
        rw [Set.indicator_of_notMem h1]
        by_cases hr₁ : r₁ ∈ Ioc 0 a
        · simp only [g, Set.indicator_of_mem hr₁, Set.indicator_of_notMem hp]
        · rw [Set.indicator_of_notMem hr₁]
    have hI : ∫ r₁ in Ioc 0 a, g r₁ u = ∫ r₁ in Ioc u a, f u :=
      hIcc.trans integral_Icc_eq_integral_Ioc
    rw [hI, setIntegral_const, Real.volume_real_Ioc_of_le hu.2]
  exact hL.trans ((integral_integral_swap hg_int).trans hR.symm)

private lemma intervalIntegral_triple_swap {f : ℝ → E} (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) :
    ∫ r₁ in (0 : ℝ)..a, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, f r₃ =
      ∫ u in (0 : ℝ)..a, ((a - u) ^ 2 / 2) • f u := by
  have hinner : ∀ r₁ ∈ Ioc 0 a,
      ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, f r₃ = ∫ u in (0 : ℝ)..r₁, (r₁ - u) • f u :=
    fun r₁ hr₁ ↦ intervalIntegral_double_swap hf hr₁.1.le
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc 0 a ∧ p.2 ∈ Ioc 0 p.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ℝ × ℝ | (0 < p.1 ∧ p.1 ≤ a) ∧ (0 < p.2 ∧ p.2 ≤ p.1)}
    refine (measurableSet_lt measurable_const measurable_fst |>.inter
      (measurableSet_le measurable_fst measurable_const)).inter
      (measurableSet_lt measurable_const measurable_snd |>.inter
        (measurableSet_le measurable_snd measurable_fst))
  let g : ℝ → ℝ → E := fun r₁ u ↦ S.indicator (fun p : ℝ × ℝ ↦ (p.1 - p.2) • f p.2) (r₁, u)
  have hg_int : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 a))) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) • f p.2) (Icc 0 a ×ˢ Icc 0 a) :=
      ((continuous_fst.sub continuous_snd).smul (hf.comp continuous_snd)).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
    have hmeas : AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 a))) :=
      ((continuous_fst.sub continuous_snd).smul
        (hf.comp continuous_snd)).aestronglyMeasurable.indicator hS
    refine Integrable.of_bound hmeas (max M 0) (.of_forall fun p ↦ ?_)
    change ‖S.indicator (fun p : ℝ × ℝ ↦ (p.1 - p.2) • f p.2) p‖ ≤ max M 0
    by_cases hps : p ∈ S
    · rw [Set.indicator_of_mem hps]
      exact (hM p ⟨Ioc_subset_Icc_self hps.1,
        Ioc_subset_Icc_self ⟨hps.2.1, hps.2.2.trans hps.1.2⟩⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hps, norm_zero]
      exact le_max_right _ _
  have hL : ∫ r₁ in (0 : ℝ)..a, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂, f r₃ =
      ∫ r₁ in Ioc 0 a, ∫ u in Ioc 0 a, g r₁ u := by
    rw [intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun r₁ hr₁ ↦ ?_
    rw [hinner r₁ hr₁, intervalIntegral.integral_of_le hr₁.1.le,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1 with u
    by_cases hu : u ∈ Ioc 0 r₁
    · have hp : (r₁, u) ∈ S := ⟨hr₁, hu⟩
      have hua : u ∈ Ioc 0 a := ⟨hu.1, hu.2.trans hr₁.2⟩
      simp only [g, Set.indicator_of_mem hu, Set.indicator_of_mem hua, Set.indicator_of_mem hp]
    · have hp : (r₁, u) ∉ S := fun h ↦ hu h.2
      rw [Set.indicator_of_notMem hu]
      by_cases hua : u ∈ Ioc 0 a
      · simp only [g, Set.indicator_of_mem hua, Set.indicator_of_notMem hp]
      · rw [Set.indicator_of_notMem hua]
  have hR : ∫ u in (0 : ℝ)..a, ((a - u) ^ 2 / 2) • f u =
      ∫ u in Ioc 0 a, ∫ r₁ in Ioc 0 a, g r₁ u := by
    rw [intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hIcc : ∫ r₁ in Ioc 0 a, g r₁ u = ∫ r₁ in Icc u a, (r₁ - u) • f u := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
      congr 1 with r₁
      by_cases h1 : r₁ ∈ Icc u a
      · have hr₁ : r₁ ∈ Ioc 0 a := ⟨hu.1.trans_le h1.1, h1.2⟩
        have hp : (r₁, u) ∈ S := ⟨hr₁, ⟨hu.1, h1.1⟩⟩
        simp only [g, Set.indicator_of_mem hr₁, Set.indicator_of_mem hp, Set.indicator_of_mem h1]
      · have hp : (r₁, u) ∉ S := fun h ↦ h1 ⟨h.2.2, h.1.2⟩
        rw [Set.indicator_of_notMem h1]
        by_cases hr₁ : r₁ ∈ Ioc 0 a
        · simp only [g, Set.indicator_of_mem hr₁, Set.indicator_of_notMem hp]
        · rw [Set.indicator_of_notMem hr₁]
    have hI : ∫ r₁ in Ioc 0 a, g r₁ u = ∫ r₁ in Ioc u a, (r₁ - u) • f u :=
      hIcc.trans integral_Icc_eq_integral_Ioc
    have hscalar : ∫ r₁ in u..a, (r₁ - u) = (a - u) ^ 2 / 2 := by
      have hd : ∀ r₁ ∈ Set.uIcc u a,
          HasDerivAt (fun x : ℝ ↦ (x - u) ^ 2 / 2) (r₁ - u) r₁ := by
        intro r₁ _
        have h1 : HasDerivAt (fun x : ℝ ↦ x - u) 1 r₁ := (hasDerivAt_id r₁).sub_const u
        have h2 := h1.pow 2 |>.div_const 2
        convert h2 using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable u a)
      simpa using hftc
    rw [hI, ← intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_smul_const, hscalar]
  exact hL.trans ((integral_integral_swap hg_int).trans hR.symm)

/-- Double space-time integral identity (`eq:levy_space_time_1_2`(2)) for any continuous path
`w`. -/
theorem levy_space_time_two {w : ℝ → E} (hw : Continuous w) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (w r₂ - w t₀) =
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 2) • pathW w t₀ t₁ +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • pathH w t₀ t₁ +
        ((t₁ - t₀) ^ 2) • pathK w t₀ t₁ := by
  set h := t₁ - t₀
  have hpos : 0 < h := sub_pos.mpr hlt
  have hh : h ≠ 0 := hpos.ne'
  let dw : ℝ → E := fun u ↦ w (t₀ + u) - w t₀
  have hdw : Continuous dw := (hw.comp (continuous_const.add continuous_id)).sub continuous_const
  have hL : ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (w r₂ - w t₀) =
      ∫ u in (0 : ℝ)..h, (h - u) • dw u := by
    have hs1 : ∀ r₁ : ℝ, ∫ r₂ in t₀..r₁, (w r₂ - w t₀) = ∫ u in (0 : ℝ)..(r₁ - t₀), dw u := by
      intro r₁
      have hs := intervalIntegral.integral_comp_add_left (fun r ↦ w r - w t₀) t₀
        (a := 0) (b := r₁ - t₀)
      simpa [dw, add_sub_cancel] using hs.symm
    simp_rw [hs1]
    have hs2 := intervalIntegral.integral_comp_add_left
      (fun r₁ ↦ ∫ u in (0 : ℝ)..(r₁ - t₀), dw u) t₀ (a := 0) (b := h)
    have hshift : ∫ r₁ in t₀..t₁, ∫ u in (0 : ℝ)..(r₁ - t₀), dw u =
        ∫ v in (0 : ℝ)..h, ∫ u in (0 : ℝ)..v, dw u := by
      simpa [h, add_sub_cancel] using hs2.symm
    rw [hshift]
    exact intervalIntegral_double_swap hdw hpos.le
  have hfn : (fun u : ℝ ↦ (h - u) • dw u) =
      fun u ↦ (h / 2) • dw u + (h / 2 - u) • dw u := by
    ext u
    rw [← add_smul]
    congr 1
    ring
  have hc1 : Continuous (fun u : ℝ ↦ (h / 2) • dw u) := continuous_const.smul hdw
  have hc2 : Continuous (fun u : ℝ ↦ (h / 2 - u) • dw u) :=
    (continuous_const.sub continuous_id).smul hdw
  rw [hL, hfn, intervalIntegral.integral_add (hc1.intervalIntegrable 0 h)
    (hc2.intervalIntegrable 0 h), intervalIntegral.integral_smul]
  have h1 : ∫ u in (0 : ℝ)..h, dw u = h • pathH w t₀ t₁ + (h / 2) • pathW w t₀ t₁ := by
    rw [pathH_eq_shifted hw hlt, pathW_eq_sub, smul_sub, smul_smul, mul_inv_cancel₀ hh, one_smul]
    module
  have h2 : ∫ u in (0 : ℝ)..h, (h / 2 - u) • dw u =
      h ^ 2 • pathK w t₀ t₁ - (h ^ 2 / 12) • pathW w t₀ t₁ := by
    rw [pathK_eq_shifted hw hlt, pathW_eq_sub, smul_add, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hh), one_smul]
    module
  rw [h1, h2]
  module

/-- Triple space-time integral identity (`eq:levy_space_time_3`) for any continuous path `w`. -/
theorem levy_space_time_three {w : ℝ → E} (hw : Continuous w) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, (w r₃ - w t₀) =
      ((1 / 24 : ℝ) * (t₁ - t₀) ^ 3) • pathW w t₀ t₁ +
        ((3 / 20 : ℝ) * (t₁ - t₀) ^ 3) • pathH w t₀ t₁ +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 3) • pathK w t₀ t₁ +
        ((t₁ - t₀) ^ 3) • pathM w t₀ t₁ := by
  set h := t₁ - t₀
  have hpos : 0 < h := sub_pos.mpr hlt
  have hh : h ≠ 0 := hpos.ne'
  let dw : ℝ → E := fun u ↦ w (t₀ + u) - w t₀
  have hdw : Continuous dw := (hw.comp (continuous_const.add continuous_id)).sub continuous_const
  have hL : ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, (w r₃ - w t₀) =
      ∫ u in (0 : ℝ)..h, ((h - u) ^ 2 / 2) • dw u := by
    have hs1 : ∀ r₂ : ℝ, ∫ r₃ in t₀..r₂, (w r₃ - w t₀) = ∫ u in (0 : ℝ)..(r₂ - t₀), dw u := by
      intro r₂
      have hs := intervalIntegral.integral_comp_add_left (fun r ↦ w r - w t₀) t₀
        (a := 0) (b := r₂ - t₀)
      simpa [dw, add_sub_cancel] using hs.symm
    have hs2 : ∀ r₁ : ℝ, ∫ r₂ in t₀..r₁, ∫ u in (0 : ℝ)..(r₂ - t₀), dw u =
        ∫ v in (0 : ℝ)..(r₁ - t₀), ∫ u in (0 : ℝ)..v, dw u := by
      intro r₁
      have hs := intervalIntegral.integral_comp_add_left
        (fun r₂ ↦ ∫ u in (0 : ℝ)..(r₂ - t₀), dw u) t₀ (a := 0) (b := r₁ - t₀)
      simpa [add_sub_cancel] using hs.symm
    simp_rw [hs1, hs2]
    have hs3 := intervalIntegral.integral_comp_add_left
      (fun r₁ ↦ ∫ v in (0 : ℝ)..(r₁ - t₀), ∫ u in (0 : ℝ)..v, dw u) t₀ (a := 0) (b := h)
    have hshift : ∫ r₁ in t₀..t₁, ∫ v in (0 : ℝ)..(r₁ - t₀), ∫ u in (0 : ℝ)..v, dw u =
        ∫ r₁ in (0 : ℝ)..h, ∫ v in (0 : ℝ)..r₁, ∫ u in (0 : ℝ)..v, dw u := by
      simpa [h, add_sub_cancel] using hs3.symm
    rw [hshift]
    exact intervalIntegral_triple_swap hdw hpos.le
  let p0 : ℝ → ℝ := fun _ ↦ (3 / 20 : ℝ) * h ^ 2
  let p1 : ℝ → ℝ := fun u ↦ (h / 2) * (h / 2 - u)
  let p2 : ℝ → ℝ := fun u ↦ h ^ 2 / 10 - u * h / 2 + u ^ 2 / 2
  have hfn : (fun u : ℝ ↦ ((h - u) ^ 2 / 2) • dw u) =
      fun u ↦ (p0 u • dw u + p1 u • dw u) + p2 u • dw u := by
    ext u
    rw [← add_smul, ← add_smul]
    congr 1
    dsimp only [p0, p1, p2]
    ring
  have hc0 : Continuous (fun u ↦ p0 u • dw u) := continuous_const.smul hdw
  have hc1 : Continuous (fun u ↦ p1 u • dw u) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).smul hdw
  have hc2 : Continuous (fun u ↦ p2 u • dw u) :=
    (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
      ((continuous_pow 2).div_const 2))).smul hdw
  rw [hL, hfn, intervalIntegral.integral_add ((hc0.intervalIntegrable 0 h).add
    (hc1.intervalIntegrable 0 h)) (hc2.intervalIntegrable 0 h),
    intervalIntegral.integral_add (hc0.intervalIntegrable 0 h) (hc1.intervalIntegrable 0 h)]
  have hi0 : ∫ u in (0 : ℝ)..h, p0 u • dw u =
      ((3 / 20 : ℝ) * h ^ 3) • pathH w t₀ t₁ + ((3 / 40 : ℝ) * h ^ 3) • pathW w t₀ t₁ := by
    simp_rw [p0]
    rw [intervalIntegral.integral_smul]
    have hdw_int : ∫ u in (0 : ℝ)..h, dw u =
        ((1 / 2 : ℝ) * h) • pathW w t₀ t₁ + h • pathH w t₀ t₁ := by
      have hs := intervalIntegral.integral_comp_add_left (fun r ↦ w r - w t₀) t₀ (a := 0) (b := h)
      have heq : ∫ u in (0 : ℝ)..h, dw u = ∫ r in t₀..t₁, (w r - w t₀) := by
        simpa [dw, h, add_sub_cancel] using hs
      exact heq.trans (levy_space_time_one hw hlt)
    rw [hdw_int]
    module
  have hK_int : ∫ u in (0 : ℝ)..h, (h / 2 - u) • dw u =
      h ^ 2 • pathK w t₀ t₁ - (h ^ 2 / 12) • (w t₁ - w t₀) := by
    rw [pathK_eq_shifted hw hlt, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hh), one_smul]
    module
  have hi1 : ∫ u in (0 : ℝ)..h, p1 u • dw u =
      ((1 / 2 : ℝ) * h ^ 3) • pathK w t₀ t₁ - ((1 / 24 : ℝ) * h ^ 3) • pathW w t₀ t₁ := by
    have hp1 : (fun u : ℝ ↦ p1 u • dw u) = fun u ↦ (h / 2) • ((h / 2 - u) • dw u) := by
      ext u; simp only [p1, smul_smul]
    rw [hp1, intervalIntegral.integral_smul, hK_int, pathW_eq_sub]
    module
  have hM_int : ∫ u in (0 : ℝ)..h, p2 u • dw u =
      h ^ 3 • pathM w t₀ t₁ + (h ^ 3 / 120) • (w t₁ - w t₀) := by
    have hM := pathM_eq_shifted hw hlt
    dsimp only [p2]
    rw [hM, smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hh), one_smul]
    module
  have hi2 : ∫ u in (0 : ℝ)..h, p2 u • dw u =
      h ^ 3 • pathM w t₀ t₁ + ((1 / 120 : ℝ) * h ^ 3) • pathW w t₀ t₁ := by
    rw [hM_int, pathW_eq_sub]
    module
  rw [hi0, hi1, hi2]
  module

end DeterministicLevyArea

/-! ### Measurability of Interval Integrals Relative to Sub-σ-Algebras -/

section MeasurableIntervalIntegral

/-- Pointwise interval Bochner integral of a path-continuous, point-measurable family
`g : ℝ → Ω → E` over `[a, b]` (`a ≤ b`) is `m`-measurable for any σ-algebra `m` on `Ω`. Proved
via equidistant Riemann sums and `measurable_of_tendsto_metrizable`. -/
theorem measurable_intervalIntegral_of_continuous_of_measurable
    {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → Ω → E}
    (hg_cont : ∀ ω, Continuous (fun t ↦ g t ω))
    (hg_meas : ∀ t ∈ Icc a b, Measurable[m] (g t)) :
    Measurable[m] (fun ω ↦ ∫ t in a..b, g t ω) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    exact measurable_const
  · let τ : ℕ → ℕ → ℝ := fun N k ↦ a + (k : ℝ) * (b - a) / (N + 1 : ℝ)
    let S : ℕ → Ω → E := fun N ω ↦
      ((b - a) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1), g (τ N k) ω
    have hτ_mem : ∀ N k, k ≤ N + 1 → τ N k ∈ Icc a b := fun N k hk ↦ by
      have hk_le : (k : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hk
      have hden : (0 : ℝ) < N + 1 := by positivity
      refine ⟨?_, ?_⟩
      · dsimp only [τ]
        have hnn : 0 ≤ (k : ℝ) * (b - a) / (N + 1 : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hab)) hden.le
        linarith
      · dsimp only [τ]
        have hfrac : (k : ℝ) * (b - a) / (N + 1 : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hden]
          nlinarith [sub_nonneg.mpr hab]
        linarith
    have hS_meas : ∀ N, Measurable[m] (S N) := fun N ↦ by
      have hsum : Measurable[m] (fun ω ↦ ∑ k ∈ Finset.range (N + 1), g (τ N k) ω) :=
        Finset.measurable_sum _ fun k hk ↦ hg_meas _
          (hτ_mem N k (Finset.mem_range.mp hk).le)
      exact hsum.const_smul ((b - a) / (N + 1 : ℝ))
    have hS_tend : Tendsto S atTop (𝓝 (fun ω ↦ ∫ t in a..b, g t ω)) := by
      rw [tendsto_pi_nhds]
      intro ω
      rw [Metric.tendsto_nhds]
      intro ε hε
      have huc : UniformContinuousOn (fun t ↦ g t ω) (Icc a b) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hg_cont ω).continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      have hba : 0 < b - a := sub_pos.mpr hlt
      obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (b - a))) (div_pos hε (by positivity))
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hN_pos : (0 : ℝ) < N + 1 := by positivity
      have hmesh : (b - a) / (N + 1 : ℝ) < δ := by
        rw [div_lt_iff₀ hN_pos]
        have h1 : b - a < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
        have h2 : (N₀ : ℝ) ≤ N + 1 := by exact_mod_cast hN.trans (Nat.le_succ N)
        exact h1.trans_le (by nlinarith)
      have hτ_mono : Monotone (τ N) := fun i j hij ↦ by
        dsimp only [τ]
        gcongr
      have hτ0 : τ N 0 = a := by simp [τ]
      have hτM : τ N (N + 1) = b := by
        dsimp only [τ]
        push_cast
        field_simp
        ring
      have hsum_int : S N ω = ∑ k ∈ Finset.range (N + 1),
          ∫ t in τ N k..τ N (k + 1), g (τ N k) ω := by
        have hstep : ∀ k, τ N (k + 1) - τ N k = (b - a) / (N + 1 : ℝ) := fun k ↦ by
          dsimp only [τ]
          push_cast
          ring
        simp_rw [intervalIntegral.integral_const, hstep, ← Finset.smul_sum]
        rfl
      have htot_int : ∫ t in a..b, g t ω = ∑ k ∈ Finset.range (N + 1),
          ∫ t in τ N k..τ N (k + 1), g t ω := by
        rw [← hτ0, ← hτM]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
          (hg_cont ω).intervalIntegrable _ _).symm
      rw [dist_eq_norm, hsum_int, htot_int, ← Finset.sum_sub_distrib]
      have hcell : ∀ k ∈ Finset.range (N + 1),
          ‖(∫ t in τ N k..τ N (k + 1), g (τ N k) ω) -
            ∫ t in τ N k..τ N (k + 1), g t ω‖ ≤
            (ε / (2 * (b - a))) * (τ N (k + 1) - τ N k) := by
        intro k hk
        have hkN : k < N + 1 := Finset.mem_range.mp hk
        have hle : τ N k ≤ τ N (k + 1) := hτ_mono (Nat.le_succ k)
        have hsub : (∫ t in τ N k..τ N (k + 1), g (τ N k) ω) -
            (∫ t in τ N k..τ N (k + 1), g t ω) =
            ∫ t in τ N k..τ N (k + 1), (g (τ N k) ω - g t ω) :=
          (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
            ((hg_cont ω).intervalIntegrable _ _)).symm
        rw [hsub, ← abs_of_nonneg (sub_nonneg.mpr hle)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hle] at ht
        have htk : τ N k ∈ Icc a b := hτ_mem N k hkN.le
        have htk1 : τ N (k + 1) ∈ Icc a b := hτ_mem N (k + 1) hkN
        have ht_mem : t ∈ Icc a b := ⟨htk.1.trans ht.1.le, ht.2.trans htk1.2⟩
        have hdt : dist (τ N k) t < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]
          have hstep : τ N (k + 1) - τ N k = (b - a) / (N + 1 : ℝ) := by
            dsimp only [τ]; push_cast; ring
          linarith [ht.2]
        rw [← dist_eq_norm]
        exact (hδ _ htk _ ht_mem hdt).le
      calc ‖∑ k ∈ Finset.range (N + 1),
              ((∫ t in τ N k..τ N (k + 1), g (τ N k) ω) -
                ∫ t in τ N k..τ N (k + 1), g t ω)‖
          ≤ ∑ k ∈ Finset.range (N + 1),
              ‖(∫ t in τ N k..τ N (k + 1), g (τ N k) ω) -
                ∫ t in τ N k..τ N (k + 1), g t ω‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1),
              (ε / (2 * (b - a))) * (τ N (k + 1) - τ N k) := Finset.sum_le_sum hcell
        _ = (ε / (2 * (b - a))) * (τ N (N + 1) - τ N 0) := by
              rw [← Finset.mul_sum, Finset.sum_range_sub (τ N)]
        _ = ε / 2 := by
              rw [hτM, hτ0]
              field_simp
        _ < ε := by linarith
    exact @measurable_of_tendsto_metrizable Ω E m _ _ _ _ S (fun ω ↦ ∫ t in a..b, g t ω)
      hS_meas hS_tend

end MeasurableIntervalIntegral

end Papers.arxiv_2508_16485

end
